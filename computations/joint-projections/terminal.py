"""Reconstruct the filtered cyclic tables from visible-support transitions."""
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean" / "IntervalCertificates"
reference = runpy.run_path(str(HERE / "twelve.py"))
raw = reference["G"]["ref"]
need = reference["need"]


def partition(graph, targets):
    """Discard dead states, then split blocks by destination set for each digit and cost."""
    live = set(targets)
    while True:
        expanded = live | {i for i, row in enumerate(graph)
                           if any(j in live for edges in row for j, _ in edges)}
        if expanded == live:
            break
        live = expanded
    blocks = [targets, live - targets]
    while True:
        number = {i: k for k, group in enumerate(blocks) for i in group}
        refined = []
        for group in blocks:
            splits = {}
            for i in group:
                sig = tuple(frozenset(number[j] for j, b in edges if j in live and b == cost)
                            for edges in graph[i] for cost in (0, 1))
                splits.setdefault(sig, set()).add(i)
            refined.extend(splits.values())
        if len(refined) == len(blocks):
            return sorted(blocks, key=min)
        blocks = refined


def transitions():
    first = [raw["initial"](z) for z in (False, True)]
    graph = []
    for i, _ in enumerate(raw["states"]):
        graph.append([raw["row"](i, d) for d in range(7)])
    need(len(graph) == 35, "visible states")
    edges = [set() for _ in range(7)]
    start = [set(), set()]
    final = set()
    for side, offset in ((0, 0), (1, 4)):
        targets = {i for i in range(len(graph)) if raw["pair"]([(i, 1)])[side]}
        groups = partition(graph, targets)
        need(len(groups) == 5 + side and groups[0] == {0}, "live partition")
        index = {i: (offset + k - 1 if k else -1)
                 for k, group in enumerate(groups) for i in group}
        final.update(index[i] for i in targets)
        for s, initial in enumerate(first):
            start[s].update(index[i] for i, _ in initial if i and i in index)
        for i in index:
            for d, outgoing in enumerate(graph[i]):
                for j, b in outgoing:
                    if j not in index:
                        continue
                    if not j:
                        need(i == b == 0, "absence loop")
                    else:
                        need(i or b, "zero-cost activation")
                        edges[d].add((index[i], index[j], b))
    need(start == [set(range(7)), set()], "two starts")
    need(final == set(range(9)) - {5}, "accepted coordinates")

    def predecessors(d, s):
        return tuple(sorted({i for i, j, _ in edges[d] if i >= 0 and j in s}))

    end = tuple(sorted(final))
    filters = {end}
    while True:
        more = {predecessors(d, s) for d in range(7) for s in filters}
        if more <= filters:
            break
        filters |= more
    filters = sorted(filters)
    prior = [[filters.index(predecessors(d, s)) for s in filters] for d in range(7)]
    credit = [0] * 9
    for _ in range(5):
        for edge_set in edges:
            for i, j, b in edge_set:
                if i >= 4:
                    credit[i] = max(credit[i], 1 + credit[j] - 3*b)
    for edge_set in edges:
        for i, j, b in edge_set:
            need(i < 0 or (i < 4) == (j < 4), "mixed side")
            need(i < 4 or 1 + credit[j] <= credit[i] + 3*b, "edge credit")
    need(len(filters) == 5 and filters[2] == end, "terminal filter")
    return edges, filters, prior, credit


def checked_data(edges, filters, prior, credit):
    """Read the three base arrays and the 13 layers from the Lean files."""
    source = (LEAN / "JointGrowth.lean").read_text(encoding="utf-8")
    for name, data in (("codes", [[sum(1 << (2+2*i+b) for i, j, b in moves if j == v)
                                   for v in range(9)] for moves in edges]),
                       ("prev", prior), ("allowance", credit)):
        text = source.split("def " + name + " ")[1].split(":=", 1)[1].split("\n\n")[0]
        need(json.loads(text.replace("!", "")) == data, name)
    masks = [sum(1 << i for i in s) for s in filters]
    need(masks == json.loads(source.split("def available")[1].split("!")[1].split(" :")[0]),
         "filters")
    tables = {}
    for suffix in ("Start", "Middle", "Late", "Cycle"):
        src = (LEAN / f"JointTerminal{suffix}.lean").read_text(encoding="utf-8")
        for r, body in re.findall(r"def tab(\d+) : Rows := (.*?)\n\n", src, re.S):
            data = json.loads(body.replace("!", "").replace("(fun _ => 0)", "[0,0,0,0,0,0,0,0,0]"))
            tables[int(r)] = [set(map(tuple, layer)) for layer in data]
            need(list(map(len, tables[int(r)])) == list(map(len, data)), "duplicate")
    need(sorted(tables) == list(range(13)), "layer range")
    return tables


def advance(row, edges):
    y = [0] * 9
    for i, j, b in edges:
        y[j] |= (1 if i < 0 else row[i]) << b
    return tuple(y)


def project(row, s):
    return tuple(x if i in s else 0 for i, x in enumerate(row))


def insert(row, e):
    """Repeat bit 3 with three times as many insertions on the first side."""
    def grow(x, a):
        middle = ((1 << a) - 1) << 3 if x & 8 else 0
        return (x & 7) | middle | ((x >> 3) << (3+a))
    return tuple(grow(x, (3 if i < 4 else 1)*e) for i, x in enumerate(row))


def flat(row):
    return all((x >> 2 & 1) == (x >> 3 & 1) for x in row)


def layer(r, old, graph, test_at=2):
    edges, filters, prior, credit = graph
    current = [set() for _ in filters]
    total = low = excess = 0
    for t, s in enumerate(filters):
        for d, moves in enumerate(edges):
            for x in old[prior[d][t]]:
                total += 1
                y = project(advance(x, moves), s)
                if r >= test_at and max(y[:4]).bit_length() < r:
                    low += 1
                elif any(3*(y[i].bit_length()-1) > r+credit[i] for i in range(4, 9)):
                    excess += 1
                else:
                    current[t].add(y)
    return current, [total, low, excess, total-low-excess, list(map(len, current))]


def check_cycle(graph, tables):
    old = [{(0,)*9} for _ in graph[1]]
    need(old == tables[0], "blank")
    report = []
    flat_edges = 0
    for r in range(1, 13):
        if r >= 10:
            for t in range(5):
                for d, moves in enumerate(graph[0]):
                    for row in old[graph[2][d][t]]:
                        need(flat(row), "flat part")
                        for e in (1, 2, 16):
                            need(insert(advance(row, moves), e) == advance(insert(row, e), moves),
                                 "commutation")
                        flat_edges += 1
        old, stats = layer(r, old, graph)
        need(old == tables[r], "stored rows")
        report.append(stats)
    need(old == [{insert(x, 1) for x in rows} for rows in tables[9]], "restart")
    for k in range(2, 65):
        if k > 4:
            for r in range(3*k-2, 3*k+1):
                old, _ = layer(r, old, graph)
                dest = r - 3*(k-4)
                need(old == [{insert(x, k-4) for x in rows} for rows in tables[dest]],
                     "additional cycle")
        final = tables[3*k] if k <= 4 else old
        need({reference["G"]["output"](x) for x in final[2]} ==
             {((2 << m)-2, (2 << k)-2) for m in (3*k-1, 3*k)}, "terminal pairs")
    return report, flat_edges


def words():
    cases = explicit = 0
    for k in range(2, 65):
        for lead in ("31", "531"):
            w = tuple(map(int, lead + "631"*(k-1)))
            expected = ((2 << len(w))-2, (2 << k)-2)
            for fixed in (False, True):
                x = raw["initial"](fixed)
                for d in w:
                    x = raw["update"](x, d)
                need(raw["pair"](x) == expected, "raw support states")
                cases += 1
                if k <= 4:
                    need(reference["direct"](w, fixed)[0] == expected, "visible supports")
                    explicit += 1
    return cases, explicit


def controls(graph, tables):
    old = tables[0]
    for r in range(1, 7):
        old, _ = layer(r, old, graph, 1)
    need(old != tables[6], "unsound first payment")
    ghost = (0,)*5 + (2, 0, 0, 0)
    need(project(ghost, graph[1][2]) == (0,)*9 and project(ghost, graph[1][1]) != (0,)*9,
         "excluded final coordinate")
    row = (4,) + (0,)*8
    need(not flat(row) and any(advance(insert(row, 1), edges) != insert(advance(row, edges), 1)
                               for edges in graph[0]), "nonflat source")
    bad = [rows.copy() for rows in tables[10]]
    bad[4].pop()
    need(layer(10, tables[9], graph)[0] != bad, "missing row")
    need({insert(x, 2) for x in tables[9][2]} != tables[12][2], "wrong expansion")
    return ["early payment", "wrong terminal filter", "nonflat source",
            "missing row", "wrong expansion"]


def main():
    graph = transitions()
    tables = checked_data(*graph)
    report, flat_edges = check_cycle(graph, tables)
    cases, explicit = words()
    print(json.dumps(dict(raw_states=35, filters=graph[1], allowance=graph[3][4:],
                          attempts_low_excess_kept_sizes=report,
                          tested_edges=sum(row[0] for row in report),
                          cycle_edges=flat_edges, caps=[2, 64], words_and_modes=cases,
                          visible_support_checks=explicit, controls=controls(graph, tables)),
                     indent=2))


if __name__ == "__main__":
    main()
