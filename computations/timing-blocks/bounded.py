"""All bounds on one change of lookup time. Integer arithmetic, Python 3.11+."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
fixed = runpy.run_path(str(HERE / "check.py"))
need = fixed["require"]


def profile(bucket, missing):
    # Index -1 admits equal-cell witnesses at budget zero.
    # Every index g >= 0 takes effect only for budgets strictly above g.
    chosen = None
    out = []
    for g, (num, den, cut, i, j) in sorted(bucket.items()):
        candidate = (Fraction(num, den), max(g, 0), cut, i, j)
        if chosen is None or candidate < chosen:
            out.append((g, str(candidate[0]), cut, i, j))
            chosen = candidate
    return {"steps": out, "undefined_from": min(missing, default=None)}


def bounds(rows, scores):
    # An independent choice of a cell at every position enlarges the model.
    # Even over that enlargement, lower-bound sum and count minus sum.
    a = [set(col) for col in zip(*rows, strict=True)]
    lo = []
    for x in "OS":
        z = sum(v for c, v in zip(a, scores) if c == {x} or (x in c and v < 0))
        n_minus_z = sum(1-v for c, v in zip(a, scores) if c == {x})
        lo.extend((z, n_minus_z))
    return lo


def vector(row, scores):
    # First position is the most significant bit.
    hi, lo = [], []
    line = [(0, 0, 0, 0)]
    n = m = z = w = 0
    for x, value in zip(row, scores, strict=True):
        if x == "O":
            n += 1
            z += value
        if x == "S":
            m += 1
            w += value
        line.append((n, m, z, w))
        top = "O" if value == 1 else "S"
        hi.append("1" if x == top else "0")
        lo.append("1" if x != "X" and x != top else "0")
    return int("".join(hi), 2), int("".join(lo), 2), line


BITS = [tuple(i for i in range(8) if b >> i & 1) for b in range(256)]


def choices(mask, npos):
    # One byte scan avoids repeated shifts on an N-bit mask.
    for byte, value in enumerate(mask.to_bytes((npos+8)//8, "little")):
        if value:
            start = npos-8*byte
            for position in BITS[value]:
                yield start-position


def solve(points, rows, scores):
    need(len(points) == len(rows) > 0 and points == sorted(set(points)))
    need(len(scores) > 0 and set(scores) <= {-1, 0, 1})
    need(all(set(row) <= set("OSX") and len(row) == len(scores) for row in rows))
    npos = len(scores)
    guard = bounds(rows, scores)
    fast = min(guard) > 0
    data = [vector(row, scores) for row in rows]
    missing, bucket = set(), {}
    checked = differing = 0
    for i, (h, l, pre) in enumerate(data):
        for j, (u, v, suf) in enumerate(data):
            x, y = sorted((i, j))
            g = -1 if i == j else points[y] - points[x+1]
            down = (u & ~h) | (l & ~v)
            up = (h & ~u) | (v & ~l)
            differing += down.bit_count() + up.bit_count()
            # Borrow into a drop iff the next different position is a rise
            # or there is no later difference. Omit the upper sign bits.
            mask = (down & ~(down-up-1)) if fast else (down | up)
            n, m, z, w = suf[-1]
            # At split zero use the same cell. A zero-gap pair can improve
            # only the cell-index tie-break, at every positive budget.
            if g <= 0:
                mask |= 1 << npos
            checked += mask.bit_count()
            for cut in choices(mask, npos):
                a, c, d, e = pre[cut]
                f, k, p, r = suf[cut]
                num = (m+c-k)*(z+d-p) - (n+a-f)*(w+e-r)
                den = (n+a-f)*(m+c-k)
                if not den:
                    need(not fast)
                    missing.add(g)
                    continue
                # Each gap bucket keeps its exact best witness before the scan.
                if g in bucket:
                    q, t, s, ii, jj = bucket[g]
                    gap = num*t-q*den
                    if gap > 0 or (gap == 0 and (cut, i, j) >= (s, ii, jj)):
                        continue
                bucket[g] = (num, den, cut, i, j)
    return dict(**profile(bucket, missing), lower_bounds=guard, fast=fast,
                evaluated=checked, differing=differing, full=(npos+1)*len(rows)**2)


def brute(points, rows, scores):
    # Short synthetic instances. Compare every trial at every budget cell.
    tests = []
    for i, first in enumerate(rows):
        for j, second in enumerate(rows):
            x, y = sorted((i, j))
            g = -1 if i == j else points[y] - points[x+1]
            for cut in range(len(scores)+1):
                n, m, z, w = fixed["tally"](first[:cut]+second[cut:], scores)
                val = Fraction(z, n)-Fraction(w, m) if min(n, m) > 0 else None
                tests.append((g, (val, max(0, g), cut, i, j)))
    changes, best = [], None
    for g in sorted(set(x[0] for x in tests)):
        row = min((v for t, v in tests if t <= g and v[0] is not None), default=None)
        if row != best:
            changes.append((g, str(row[0]), *row[2:]))
            best = row
    result = solve(points, rows, scores)
    need(result["steps"] == changes)
    need(result["undefined_from"] == min((g for g, v in tests if v[0] is None), default=None))
    return result["fast"]


def synthetic(size):
    # Interleaving all three labels and all score signs. A common eight-position
    # tail forces both means strictly inside (0,1), including the worst case.
    cases = 0
    for a, b, c in product(product("OSX", repeat=size), repeat=3):
        for score in product((-1, 0, 1), repeat=size):
            rows = ["".join(x) for x in (a, b, c)]
            pts = [-500, -1, 500]
            brute(pts, rows, score)
            need(brute(pts, [r+"OOOOSSSS" for r in rows], score+(1,1,1,0)*2))
            cases += 1
    return cases


def main():
    need(sha256((HERE/"bounded-plan.md").read_bytes()).hexdigest() ==
         "2e47d8933ae574374880a560483ed0c44c4362cd6f51307d215e4159bce26fc3")
    read = lambda file: json.loads((HERE/file).read_text())
    features, tables, old = map(read, ("features.json", "cells.json", "robust.json"))
    if sys.argv[1:] == ["--full"]:
        print("synthetic pairs", synthetic(2))
        return
    need(len(sys.argv) == 1)
    out = {"synthetic_pairs": synthetic(1)}
    for group, names in (("single", fixed["NEW"]), ("earlier", fixed["OLD"])):
        out[group] = {}
        for name in names:
            cells = fixed["decode"](features[name], tables[name])
            pts = sorted(cells)
            result = {}
            for q in ("10", "8"):
                z = ["-0+".index(x)-1 for x in features[name]["scores"][q]]
                calc = solve(pts, [cells[x] for x in pts], z)
                before = old[group][name][q]
                need(calc["steps"][0][1] == before["continuous"]["minimum"][0])
                need(calc["steps"][-1][1] == before["jump"]["minimum"][0])
                need(calc["undefined_from"] is None and calc["fast"])
                result[q] = calc
            out[group][name] = result
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
