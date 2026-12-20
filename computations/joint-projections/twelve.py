"""Read the projected certificate and check cap four by separate enumeration."""
from pathlib import Path
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean" / "IntervalCertificates"
G = runpy.run_path(str(HERE / "growth.py"))
R = runpy.run_path(str(HERE / "reverse.py"))
LIVE = (0, 511, 479, 439, 17)
CREDIT = (2, 1, 0, 1, 1)
PREV = ((0, 3, 3, 4, 0),)*2 + ((0, 1, 1, 4, 0),)*2 + (
    (0, 1, 1, 2, 0),)*2 + ((0, 1, 1, 2, 2),)


def need(x, label):
    if not x:
        raise ArithmeticError(label)


def direct(word, fixed):
    """Check visible supports, retaining a minimal antichain in cardinality order."""
    ref = G["ref"]
    step, labels = ref["step"], ref["label"]
    histories = {(0, 0)} if fixed else {(i, labels[i]) for i in range(6)}
    for d in word:
        histories = {(j, (x << 3) | (v << 2) | labels[j])
                     for i, x in histories for v in (0, 1) for j in step(i, v, d)}
    supports = {x for j, x in histories if j}
    order = sorted(supports, key=int.bit_count)
    paid = sum(4 << (3*i) for i in range(len(word)))
    minima = []
    p = q = 0
    for x in order:
        count = 1 << (x & paid).bit_count()
        p |= count
        if not any(y & x == y for y in minima):
            minima.append(x)
            q |= count
    return (p, q), len(supports), len(minima)


def full(fixed):
    """Keep one lexicographically first word for every untrimmed record."""
    rows = {G["init"](fixed): ()}
    first, sizes, layers = {}, [], []
    for _ in range(12):
        following = {}
        for row, word in rows.items():
            for d, y in enumerate(G["successors"](row)):
                following.setdefault(y, word + (d,))
        rows = following
        sizes.append(len(rows))
        layer = set()
        for row, word in rows.items():
            p, q = G["output"](row)
            if q < 32:
                layer.add((p, q))
                first.setdefault((p, q), word)
        layers.append(layer)
    totals = [0, 0]
    for key, word in first.items():
        found, supports, minimal = direct(word, fixed)
        need(found == key, "visible support")
        need(all(key not in layer for layer in layers[:len(word)-1]), "first appearance")
        totals[0] += supports
        totals[1] += minimal
    return layers, first, sizes, totals


def code(x, b, i):
    return (x >> (b*i)) % (1 << b)


def pack(vs, b):
    need(all(0 <= x < (1 << b) for x in vs), "overflow")
    return sum(x << (b*i) for i, x in enumerate(vs))


def decode(path):
    text = path.read_text(encoding="utf-8")
    return {name: [int(m, 16) for m in re.findall(r"0x[0-9a-f]+", body)]
            for name, body in re.findall(r"^def (\w+) : [^\n]*? :=(.*?)(?=\n\n)",
                                         text, re.M | re.S)}


def rebuild():
    """Regenerate all numbers in the two packed data files from the recurrence."""
    old = [[(0,)*9] for _ in LIVE]
    numbers = {}
    audit = []
    for r in range(1, 13):
        current = [[] for _ in LIVE]
        active = range(5) if r <= 10 else (1, 3) if r == 11 else (2,)
        attempts = rejected = 0
        for t in active:
            target = {}
            back, columns = [], []
            for d in range(7):
                out = []
                for i, x in enumerate(old[PREV[d][t]]):
                    attempts += 1
                    y = tuple(v if LIVE[t] >> j & 1 else 0
                              for j, v in enumerate(tuple(G["successors"](x))[d]))
                    bad = next((j for j in range(4, 9)
                                if 3*(y[j].bit_length()-1) > r+CREDIT[j-4]), None)
                    if bad is not None:
                        rejected += 1
                        out.append(4500 + bad)
                    else:
                        if y not in target:
                            target[y] = len(target)
                            back.append(7*i+d)
                        out.append(target[y])
                columns.append(pack(out, 13))
            current[t] = list(target)
            numbers[f"f{r}_{t}"] = columns
            numbers[f"b{r}_{t}"] = [pack(back, 13)]
        numbers[f"tab{r}"] = [pack(col, 13) for rows in current for col in zip(*rows)]
        audit.append([attempts, rejected, sum(map(len, current))])
        old = current
    terminal = [G["output"](row) for row in old[2]]
    reps = {}
    for i, pair in enumerate(terminal):
        reps.setdefault(pair, i)
    keys = sorted(reps)
    numbers["representatives"] = [pack([reps[k] for k in keys], 10)]
    numbers["classes"] = [pack([keys.index(k) for k in terminal], 10)]
    return numbers, audit, keys


def dimensions():
    text = (LEAN / "JointLayersData.lean").read_text(encoding="utf-8")
    by_depth = {int(r): [int(s) if s else 0 for s in re.findall(r"⟨(\d+),|blank", body)]
                for r, body in re.findall(r"^def tab(\d+) : [^\n]*? :=(.*?)(?=\n\n)",
                                          text, re.M | re.S) if r != "0"}
    for r in range(1, 13):
        present = tuple(i for i, n in enumerate(by_depth[r]) if n)
        active = tuple(range(5)) if r <= 10 else (1, 3) if r == 11 else (2,)
        need(len(by_depth[r]) == 5 and present == active, "filter selection")
    return by_depth


def verify(numbers, dims):
    """Check decoded pointers by meaning, independently of how rows were sorted."""
    old = [[(0,)*9] for _ in LIVE]
    for r, ns in sorted(dims.items()):
        data = iter(numbers[f"tab{r}"])
        current = []
        for t, n in enumerate(ns):
            if not n:
                current.append([])
                continue
            cols = [next(data) for _ in range(9)]
            rows = [tuple(code(c, 13, i) for c in cols) for i in range(n)]
            current.append(rows)
            for d, col in enumerate(numbers[f"f{r}_{t}"]):
                for i, x in enumerate(old[PREV[d][t]]):
                    y = tuple(G["successors"](x))[d]
                    u = code(col, 13, i)
                    if u < n:
                        need(all(rows[u][j] == y[j] for j in range(9) if LIVE[t] >> j & 1),
                             "forward witness")
                    else:
                        j = u % 9
                        need(j >= 4 and LIVE[t] >> j & 1 and
                             y[j] >> ((r+CREDIT[j-4])//3+1), "violation witness")
            for i, row in enumerate(rows):
                j, d = divmod(code(numbers[f"b{r}_{t}"][0], 13, i), 7)
                src = old[PREV[d][t]]
                need(j < len(src), "missing source")
                y = tuple(G["successors"](src[j]))[d]
                need(all(row[l] == y[l] for l in range(9) if LIVE[t] >> l & 1), "source update")
        old = current
    terminal = [G["output"](x) for x in old[2]]
    keys = []
    for i in range(105):
        j = code(numbers["representatives"][0], 10, i)
        need(j < len(terminal), "representative index")
        key = terminal[j]
        need(key not in keys and key[1] < 32, "terminal key")
        keys.append(key)
    for j, pair in enumerate(terminal):
        i = code(numbers["classes"][0], 10, j)
        need(i < len(keys) and keys[i] == pair, "inverse selector")
    return keys


def negative_controls(numbers, dims):
    rejected = []
    for name, width, replacement, label in (
            ("f12_2", 13, 4500, "violation witness"),
            ("b12_2", 13, 8191, "missing source"),
            ("representatives", 10, 1023, "representative index"),
            ("classes", 10, 1023, "inverse selector")):
        altered = numbers.copy()
        altered[name] = numbers[name].copy()
        x = altered[name][0]
        altered[name][0] = x - code(x, width, 0) + replacement
        try:
            verify(altered, dims)
        except ArithmeticError as exc:
            need(str(exc) == label, "unexpected rejection")
            rejected.append(label)
        else:
            raise ArithmeticError("accepted altered field")
    return rejected


def short_selectors(keys):
    """Read the seven-step rows and the two shorter certificate lists."""
    text = (LEAN / "JointLayersTen.lean").read_text(encoding="utf-8")
    for marker, suffix in (("A", "Free"), ("B", "AbsentStart")):
        name = marker.lower() + "7"
        source = (LEAN / f"JointFinite{suffix}.lean").read_text(encoding="utf-8")
        body = source.split(f"def {name} : Table := ⟨")[1].split("]")[0]
        count = int(body.split(",")[0])
        masks = [int(m, 16) for m in re.findall(r"0x[0-9a-f]+", body)]
        need(len(masks) == 9, "prefix columns")
        for mode, length, expected in (("ten", 3, keys[:103]), ("eleven", 4, keys[103:104])):
            raw = text.split(f"def {mode}{marker} :")[1].split(":=")[1].split("\n\n")[0]
            found = []
            for v in map(int, re.findall(r"\d+", raw)):
                i = v // (7**length)
                need(i < count, "prefix index")
                x = tuple(code(c, 8, i) for c in masks)
                for j in reversed(range(length)):
                    x = tuple(G["successors"](x))[v // (7**j) % 7]
                found.append(G["output"](x))
            need(found == expected, "short selectors")


def read_certificate():
    numbers = decode(LEAN / "JointLayersData.lean")
    numbers.update(decode(LEAN / "JointLayersIndex.lean"))
    dims = dimensions()
    keys = verify(numbers, dims)
    rejected = negative_controls(numbers, dims)
    expected, audit, reference = rebuild()
    need({k: v for k, v in numbers.items() if v} == expected, "certificate fields")
    need(keys == reference, "terminal order")
    short_selectors(keys)
    return audit, set(keys), rejected


def digits(w):
    return "".join(map(str, w))


def main():
    audit, accepted, rejected = read_certificate()
    free, a, counts, visits = full(False)
    fixed, b, sizes, absent_visits = full(True)
    rev, pairs = R["run"](4)
    need(accepted == free[-1] == fixed[-1] == set(pairs), "four-way set equality")
    short = free[0] | free[1]
    need(short == {(1, 1), (3, 3), (7, 3), (7, 7)} and not short & accepted, "exceptions")
    need(set(a) == accepted | short and set(b) == accepted, "union")
    need(len(accepted) == rev["persistent"] == 105 and len(a) == rev["total"] == 109, "size")
    need([v for _, v in rev["layers"]] == list(map(len, fixed)), "right-to-left counts")
    need(free[8:] == fixed[8:], "same from nine through twelve")
    for n in range(10, 13):
        need(free[n-1] == {k for k in accepted if k[0] < (2 << n)}, "late cutoff")
    missing = sorted(k for k in accepted - free[8] if k[0] < 1024)
    need(missing == [(502, 18), (504, 24), (1018, 26)], "early exceptions")
    totals = list(map(sum, zip(*audit)))
    need(totals == [15046, 5151, 3782], "transition totals")
    print(json.dumps(dict(cap=4, projected=audit, checks=totals,
                          free_rows=counts, absent_rows=sizes,
                          free_counts=list(map(len, free)), absent_counts=list(map(len, fixed)),
                          visible=visits, absent_visible=absent_visits,
                          witnesses_checked=len(a)+len(b), rejected_controls=rejected,
                          reverse_digest=rev["pairs_digest"],
                          persistent=len(accepted), total=len(a), early_exceptions=missing,
                          short=[[p, q, digits(a[p, q])] for p, q in sorted(short)],
                          witnesses=[[p, q, digits(a[p, q]), digits(b[p, q])]
                                     for p, q in sorted(accepted)]), indent=2))


if __name__ == "__main__":
    main()
