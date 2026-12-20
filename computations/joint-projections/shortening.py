"""Independent finite checks of common-prefix exits and full-width obstructions."""
from pathlib import Path
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
TERMINAL = runpy.run_path(str(HERE / "terminal.py"))
RAW = TERMINAL["raw"]
LEAN = TERMINAL["LEAN"]
EDGES, FILTERS, PRED, CREDIT = TERMINAL["transitions"]()
ABSENT, FREE = (0,)*9, (1,)*7 + (0, 0)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def tables(group, name):
    """Parse only numeral lists and tuples, with no code evaluation."""
    rows = {}
    for p in sorted(LEAN.glob("JointShort" + group + "*.lean")):
        text = p.read_text(encoding="utf-8")
        for r, body in re.findall(r"def " + name + r"(\d+) : [^=]+= (.*?)\n\n", text, re.S):
            check(int(r) not in rows, "duplicate layer")
            parts = json.loads(body.replace("!", "").replace("(", "[").replace(")", "]"))
            if name in ("states", "layer"):
                masks = [set(map(tuple, group)) for group in parts]
                check(len(masks) == 5 and all(len(x) == len(y) for x, y in zip(masks, parts)),
                      "duplicate or missing row")
                parts = masks
            rows[int(r)] = parts
    return rows


def output(x):
    return x[0] | x[1] | x[2] | x[3], x[4] | x[6] | x[7] | x[8]


def update(x, d):
    y = [0]*9
    for i, j, b in EDGES[d]:
        y[j] |= 2 if i < 0 else (x[i] << b)
    return tuple(y)


def live(x, s):
    return tuple(b if i in FILTERS[s] else 0 for i, b in enumerate(x))


def expand(x, t):
    """Count-set implementation of repeating bit 4."""
    def repeat(a, delta):
        return sum(1 << i for i in range(a.bit_length()+delta)
                   if a >> (i if i < 4 else max(4, i-delta)) & 1)
    return tuple(repeat(a, (3 if j < 4 else 1)*t) for j, a in enumerate(x))


def flat(x):
    return all((a >> 3 & 3) in (0, 3) for a in x)


def execute(x, digits, smooth=False):
    for d in digits:
        check(0 <= d <= 6, "invalid digit")
        if smooth:
            check(flat(x), "non-flat source")
        x = update(x, d)
    return x


def witness(r, word_data):
    a, b, c = word_data
    check(len(a) + len(c) + 2 == r, "bad exit length")
    x = execute(FREE, a)
    check(x == execute(ABSENT, a), "initial conventions disagree")
    if r <= 16:
        check(not b, "early repetition")
        return execute(x, c)
    check(len(b) == 3, "bad repeat length")
    check(execute(x, b, True) == expand(x, 1), "bad repeat")
    y = execute(x, c, True)
    for t in (2, 5, 16):
        check(execute(x, t*b + c) == expand(y, t), "repeat at extra depth")
    return y


def edges(rows, depth, slack, shadow=False):
    counts = [0, 0, 0]
    dest = [set() for _ in FILTERS]
    for s in range(len(FILTERS)):
        for d in range(7):
            for x in rows[PRED[d][s]]:
                counts[0] += 1
                y = live(update(x, d), s)
                if shadow and not (output(y)[0] >> depth & 1):
                    counts[1] += 1
                elif any(3 * (y[i].bit_length()-1) > depth + slack + CREDIT[i]
                         for i in range(4, 9)):
                    counts[2] += 1
                else:
                    if shadow:
                        low = tuple(b & (7 | 1 << depth) for b in y[:4])
                        top = tuple(0 if b.bit_length() <= depth//3 else 1 << (b.bit_length()-1)
                                    for b in y[4:])
                        y = low + top
                    dest[s].add(y)
    return dest, counts


def shorten():
    layers = tables("Level", "layer")
    exits = tables("Level", "exits")
    final = tables("Level", "final")
    check(sorted(layers) == list(range(20)) and sorted(exits) == list(range(1, 20))
          and sorted(final) == [6, 9, 12, 15, 18], "incomplete tables")
    rows = [{ABSENT} for _ in FILTERS]
    check(rows == layers[0], "initial rows")
    results = []
    ends = {}
    for r in range(1, 20):
        if r >= 17:
            check(all(flat(x) for group in rows for x in group), "non-flat residual")
        moved, (tested, _, pruned) = edges(rows, r, 0)
        for s, words in enumerate(exits[r]):
            for w in words:
                x = live(witness(r, w), s)
                check(x in moved[s], "irrelevant exit")
                moved[s].remove(x)
        rows = moved
        check(rows == layers[r], "incorrect residuals")
        results.append([tested, pruned, sum(map(len, exits[r])), list(map(len, rows))])
        if r in final:
            keys = set(map(output, rows[2]))
            small = {k for k in keys if k[0].bit_length() < r}
            check({output(witness(r, w)) for w in final[r]} == small, "missing terminal")
            check(len(keys-small) == 2, "residual high outputs")
            ends[str(r)] = [len(small), 2]
    check(all(block <= {expand(x, 1) for x in source}
              for block, source in zip(rows, layers[16])), "restart")
    return results, ends


def lower():
    front = tables("Front", "states")
    rows = [{live(FREE, s), ABSENT} for s in range(5)]
    check(sorted(front) == list(range(10)) and rows == front[0], "bad initial front")
    report = []
    for r in range(1, 10):
        rows, data = edges(rows, r, 3, True)
        check(rows == front[r], "front mismatch")
        report.append(data + [list(map(len, rows))])
    def lift(x):
        return tuple((a & 7) | ((a & 64) << 3) for a in x[:4]) + tuple(a << 1 for a in x[4:])
    check([{lift(x) for x in g} for g in front[6]] == rows, "shadow loop")
    check(all(output(x)[0] & 4 for x in front[6][2]), "missing count two")
    return report


def common_words():
    """Track a free and an absent-start row under the same digits."""
    rows = {(FREE, ABSENT)}
    sizes = []
    by_length = {}
    for r in range(1, 8):
        rows = {(update(x, d), update(y, d)) for x, y in rows for d in range(7)}
        free = {x for x, _ in rows}
        equal = {x for x, y in rows if x == y}
        simple = set(map(output, free))
        identical = set(map(output, equal))
        by_length[r] = [sorted(key for key in set(map(output, side)) if key[1] < 8)
                        for side in (free, {y for _, y in rows})]
        if r >= 3:
            check(identical == simple, "joint outputs from three to seven")
        if r == 7:
            check(equal == free, "all free prefixes at seven")
        sizes.append([len(rows), len(free), len(equal), len(simple), len(identical)])
    stable = set(by_length[6][1])
    check(len(stable) == 12, "cap two")
    for r in range(1, 7):
        allowed = sorted(key for key in stable if key[0] < 2 << r)
        check(allowed == by_length[r][1], "absent start at cap two")
        check((allowed == by_length[r][0]) == (r >= 4), "free start at cap two")
    check((4, 4) not in by_length[3][0] and (4, 4) in by_length[3][1], "three-letter gap")
    return sizes, [list(map(len, by_length[r])) for r in range(1, 7)]


def gap_family():
    total = direct = 0
    for k in range(3, 65):
        w = tuple(map(int, '531' + '631'*(k-3) + '6630'))
        expected = ((1 << (3*k-2))-6, (2 << k)-6)
        for absent in (False, True):
            x = RAW["initial"](absent)
            for d in w:
                x = RAW["update"](x, d)
            check(RAW["pair"](x) == expected, "full support automaton")
            total += 1
            if k in (3, 4):
                check(TERMINAL["reference"]["direct"](w, absent)[0] == expected,
                      "direct support enumeration")
                direct += 1
    return total, direct


def controls():
    # These changes are made to local copies of a single exit.
    a, b, c = tables("Level", "exits")[17][4][0]
    tested = []
    for kind, r, word_data in [
            ("length", 18, (a, b, c)),
            ("short block", 17, (a, b[:2], c)),
            ("block action", 17, (a, [0, 0, 0], c)),
            ("different starts", 17, ([6]*len(a), b, c)),
            ("digit domain", 17, (a, b, c[:-1]+[7]))]:
        try:
            witness(r, word_data)
        except ValueError as err:
            tested.append([kind, str(err)])
        else:
            raise ValueError("mutation accepted")
    return tested


def main():
    work, ends = shorten()
    shadow = lower()
    sizes, two = common_words()
    words, direct = gap_family()
    print(json.dumps(dict(
        positions=19,
        shortening_attempts_excess_exits_sizes=work,
        shortening_attempts=sum(row[0] for row in work),
        exit_words=sum(row[2] for row in work),
        final_exit_and_high_counts=ends,
        lower_attempts_not_full_excess_sizes=shadow,
        lower_attempts=sum(row[0] for row in shadow),
        joint_free_equal_freeOutputs_equalOutputs=sizes,
        cap_two_free_absent=two,
        gap_caps=[3, 64], gap_words_with_starts=words, explicit_support_tests=direct,
        controls=controls()), indent=2))


if __name__ == "__main__":
    main()
