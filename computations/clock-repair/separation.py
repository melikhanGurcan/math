"""Check three failure counts from explicit scalar lists and unique active pairs."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path
import runpy

checks = runpy.run_path(str(Path(__file__).resolve().with_name("centre_tests.py")))
pivot, group, base = (checks[k] for k in ("prior", "alg", "base"))
need = base["need"]


def examples(m):
    need(type(m) is int and m > 0)
    original, L, U = pivot["staircase"](m)
    merged = [(0, 0, 0, 0)]
    for j in range(1, m+1):
        power = 3**(m-j)
        merged.append((-(m+1)*U, -j*power, 1, power))
    merged.append((0, 0, 2, 0))
    yield "merged", merged, L, U
    reflected = [(-b, -a, -s, w) for a, b, s, w in reversed(original)]
    yield "reflected", reflected+[(U, U, 1, U//m)], L, U
    if m >= 3:
        twin = (m, (m+1)*U, -2, 1)
        extra = (6*3**(m-1), U, 1, 2*3**(m-1))
        yield "skip", reflected+[extra, twin], L, U


def tables(rows, L, U):
    """Every triple belongs to one slope and one oriented pivot class."""
    left, right, centres = [defaultdict(Q) for _ in range(3)]
    for key in base["keys"](rows):
        d, t = base["line"](rows, L, U, key)
        if d <= 0:
            continue
        # These examples have no endpoint jump and no permanent conflicts.
        need(t > 0 and key[0] in ("upper", "lower"))
        kind, i, j, k = key
        r = Q(d, t)
        slope = rows[j][2]
        centres[slope] = max(r, centres[slope])
        if kind == "upper":
            left[j, k] = max(r, left[j, k])
        else:
            right[i, j] = max(r, right[i, j])
    return left, right, centres


def select(rows, r, L, U):
    """Enumerate all strictly ordered pairs. Reject tied maximizers."""
    den, num = r.denominator, r.numerator
    bounds = [(i, s, den*a-num*w, den*b+num*w)
              for i, (a, b, s, w) in enumerate(rows)]
    x, y = L*den, 1
    pair = None
    for i, s, a, _ in bounds:
        for j, t, _, b in bounds:
            if s >= t:
                continue
            diff = (a-b)*y-x*(t-s)
            if diff > 0:
                x, y, pair = a-b, t-s, (i, j)
            elif diff == 0:
                pair = None
    need(pair is not None and x <= U*den*y)
    return pair


def routes(rows, L, U, opt):
    left, right, centres = tables(rows, L, U)
    traces = [[], [], []]
    for index, trace in enumerate(traces):
        r = Q(0)
        while r < opt:
            i, j = pair = select(rows, r, L, U)
            mid = rows[i if left[pair] > r else j][2]
            p = max(left[pair], right[pair])
            g = centres[mid]
            need(r < min(p, g) <= max(p, g) <= opt)
            r = (p, g, max(p, g))[index]
            trace.append((pair, mid, r))
    return traces


def verify(rows, L, U, small):
    p, g = [], []
    cp = pivot["solve"](rows, L, U, p)
    cg = group["solve"](rows, L, U, g)
    ref = base["solve"](rows, L, U)
    need(cp[:3] == cg[:3] == ref[:3])
    base["verify"](rows, L, U, cp)
    base["verify"](rows, L, U, ref)
    pivot["check_trace"](rows, L, U, p, cp)
    checks["replay"](rows, L, U, cg, g)
    if small:
        need(base["eliminate"](rows, L, U) == ref[0])
    paths = routes(rows, L, U, ref[0])
    need([(key, r) for key, _, r in paths[0]] ==
         [(key, r) for key, _, _, r, _ in p])
    need([(mid, r) for _, mid, r in paths[1]] ==
         [(mid, r) for mid, _, r, _ in g])
    return ref[:3], [[r for _, _, r in path] for path in paths]


def predicted(m, name):
    steps = list(range(1, m+1))
    if name == "merged":
        return [steps, [m], [m]]
    if name == "reflected":
        t = Q(1+3*m*m, 1+3*m)
        few = [t] if m == 1 else [t, m]
        return [few, steps, few]
    need(name == "skip" and m >= 3)
    jumps = [Q(7, 3)]+steps[2:]
    return [jumps, [1, m], jumps]


def five():
    rows = [(-19, 55, 0, 5), (34, 98, 5, 5), (-97, -91, 6, 8),
            (61, 111, 7, 5), (-76, -24, 8, 4)]
    ans, paths = verify(rows, -300, 300, True)
    need(ans == (Q(984, 91), Q(-80, 7), Q(-6649, 91)))
    long = [Q(277, 26), Q(237, 22), ans[0]]
    need(paths == [long, [Q(604, 75), ans[0]], long])
    return dict(fit=list(map(str, ans)), jumps=[list(map(str, t)) for t in paths])


def main(full):
    data = {}
    sizes = [*range(1, 9), 12, 16, 24, 32, 48, 64] if full else [1, 2, 3, 4, 8, 12]
    instances = eliminated = 1
    example = five()
    for m in sizes:
        outcomes = data[str(m)] = {}
        for name, rows, L, U in examples(m):
            ans, traces = verify(rows, L, U, m <= 8)
            need(ans == (m, 0, 0) and traces == predicted(m, name))
            outcomes[name] = [len(trace) for trace in traces]
            instances += 1
            eliminated += int(m <= 8)
    return dict(order=["pivot", "group", "combined"], by_size=data,
                five_rows=example, cases=instances, traces=3*instances,
                separate_eliminations=eliminated)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--full", action="store_true")
    print(json.dumps(main(parser.parse_args().full), indent=2))
