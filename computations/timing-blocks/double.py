"""Two time changes with a shared real variation budget. Python 3.11+."""
from bisect import bisect_left
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "check.py"))
need, tally = base["require"], base["tally"]
bounds = runpy.run_path(str(HERE / "bounded.py"))["bounds"]
DWELL = (1, 60, 300)
# A tag of h counts as h/2 ms. Odd tags represent the right limit.
REAL = (0, 1, 160, 161, 200)
GRID = (2000, 4000)


def read(f):
    return json.loads((HERE / f).read_text())


def intervals(points, continuous):
    need(bool(points) and sorted(set(points)) == points)
    return [(a, b) for a, b in zip(points, points[1:]+points[-1:] if continuous else points)]


def tags(cells, continuous):
    # Minimal tag for a pair. In a mixed triple every active bound is
    # strict on the half-open partition. Use a single strictness bit.
    return [[max(c-b, a-d, 0) for c, d in cells] for a, b in cells]


def required(i, j, k, dist, continuous):
    return 2*max(dist[i][k], dist[i][j]+dist[j][k]) + int(continuous and not i == j == k)


def explicit(cells, continuous, i, j, k):
    # Independent integer endpoint construction in quarter milliseconds.
    # Any admissible mixed triple admits a witness on this grid for half-ms budgets.
    def ends(h):
        a, b = cells[h]
        return {4*a, 4*b-int(a < b and continuous)}
    v, x, y, z = min((abs(x-y)+abs(y-z), x, y, z)
                     for x, y, z in product(ends(i), ends(j), ends(k)))
    return (v+1)//2, [x, y, z]


def stats(row, scores):
    out = [(0, 0, 0, 0)]
    n = m = z = w = 0
    for label, v in zip(row, scores, strict=True):
        if label == 'O':
            n += 1
            z += v
        elif label == 'S':
            m += 1
            w += v
        out.append((n, m, z, w))
    return out


def diff(a, b):
    return a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3]


def records(row, other, n, x, y, fast):
    # One traversal builds the outer prefix and suffix lists. A prefix
    # is replaced only by an earlier one, a suffix only by a later one.
    end = diff(x[-1], y[-1])
    changed = [h for h in range(n) if row[h] != other[h]]
    left = [(h, *diff(x[h], y[h])) for h in [0]+[t+1 for t in changed]]
    right = [(h, *diff(end, diff(x[h], y[h]))) for h in [n]+changed[::-1]]
    if not fast:
        return left, right
    def trim(data):
        frontier, out = [], []
        for item in data:
            t, a, b, v, w = item
            key = v, v-a, -w, b-w
            if any(e <= v and f <= v-a and g <= -w and h <= b-w
                   for e, f, g, h in frontier):
                continue
            frontier = [(e, f, g, h) for e, f, g, h in frontier
                        if e < v or f < v-a or g < -w or h < b-w]
            frontier.append(key)
            out.append(item)
        return out
    return trim(left), trim(right)


def better(pool, slot, n, m, z, w, *tie):
    p, q = m*z-n*w, n*m
    if q == 0:
        return False
    before = pool[slot]
    if before is None or p*before[1] < q*before[0] or (
            p*before[1] == q*before[0] and tie < before[2:]):
        pool[slot] = (p, q, *tie)
    return True


def report(row):
    return [str(Fraction(*row[:2])), *row[2:]] if row else None


def solve(points, rows, scores, continuous, budgets, dwell):
    n, h = len(scores), len(points)
    need(h == len(rows) and set(scores) <= {-1, 0, 1})
    need(all(len(s) == n and set(s) <= set("OSX") for s in rows))
    need(sorted(set(budgets)) == list(budgets) and budgets[0] >= 0)
    need(sorted(set(dwell)) == list(dwell) and 0 < dwell[0] <= dwell[-1] <= n)
    cells = intervals(points, continuous)
    g = tags(cells, continuous)
    fast = min(bounds(rows, scores)) > 0
    data = [stats(row, scores) for row in rows]
    best = [[None]*len(dwell) for _ in budgets]
    single = [None]*len(budgets)
    unknown = [[False]*len(dwell) for _ in budgets]
    unseen = [False]*len(budgets)
    triples = count = 0
    for j in range(h):
        a, b, v, w = data[j][-1]
        near = [i for i in range(h) if 2*g[i][j] <= budgets[-1]]
        indices = {i: records(rows[i], rows[j], n, data[i], data[j], fast)
                   for i in near}
        for i in near:
            prefix = indices[i][0]
            r = bisect_left(budgets, required(i, j, j, g, continuous))
            if r == len(budgets):
                continue
            for t, c, d, l, f in prefix:
                if not better(single, r, a+c, b+d, v+l, w+f, t, i, j):
                    unseen[r] = True
            for k in near:
                r = bisect_left(budgets, required(i, j, k, g, continuous))
                if r == len(budgets):
                    continue
                triples += 1
                suffix = indices[k][1]
                for t, c, d, l, f in prefix:
                    if n-t < dwell[0]:
                        break
                    for u, e, y, p, q in suffix:
                        if u-t < dwell[0]:
                            break
                        count += 1
                        m = bisect_left(dwell, u-t+1)-1
                        if not better(best[r], m, a+c+e, b+d+y, v+l+p, w+f+q, t, -u, i, j, k):
                            unknown[r][m] = True
    result = []
    def smallest(choices):
        return min((x for x in choices if x is not None),
                   key=lambda x: (Fraction(*x[:2]), x[2:]), default=None)
    for r, tag in enumerate(budgets):
        s = report(smallest(single[:r+1]))
        if s is not None:
            val, cut, i, j = s
            need(explicit(cells, continuous, i, j, j)[0] <= tag)
            need(value(rows[i][:cut]+rows[j][cut:], scores) == val)
        answers = []
        for d, length in enumerate(dwell):
            ans = report(smallest(x for row in best[:r+1] for x in row[d:]))
            if ans is not None:
                ans[2] *= -1
                val, t, u, i, j, k = ans
                need(u-t >= length and value(rows[i][:t]+rows[j][t:u]+rows[k][u:], scores) == val)
                cost, xyz = explicit(cells, continuous, i, j, k)
                need(cost <= tag)
                ans.append(xyz)
            missing = any(x for row in unknown[:r+1] for x in row[d:])
            answers.append([ans, missing])
        result.append([tag, s, any(unseen[:r+1]), answers])
    return dict(guard=fast, triples=triples, evaluated=count, profiles=result)


def value(labels, scores):
    n, m, z, w = tally(labels, scores)
    return str(Fraction(z, n)-Fraction(w, m)) if min(n, m) else None


def direct(points, rows, scores, continuous, budgets, dwell):
    # Very small instances only. No event or dominance pruning.
    n = len(scores)
    intervals_ = intervals(points, continuous)
    cases = []
    for i, j, k in product(range(len(points)), repeat=3):
        cost, xyz = explicit(intervals_, continuous, i, j, k)
        for t in range(n):
            for u in range(t+1, n+1):
                v = value(rows[i][:t]+rows[j][t:u]+rows[k][u:], scores)
                cases.append((cost, u-t, (Fraction(v) if v else None, t, -u, i, j, k, xyz)))
    res = solve(points, rows, scores, continuous, budgets, dwell)
    for tag, _, _, answers in res["profiles"]:
        for m, (answer, missing) in zip(dwell, answers, strict=True):
            choices = [v for c, d, v in cases if c <= tag and d >= m]
            need(missing == any(v[0] is None for v in choices))
            v = min((x for x in choices if x[0] is not None), default=None)
            truth = None if v is None else [str(v[0]), v[1], -v[2], *v[3:]]
            need(answer == truth)
    return res


def synthetic(full):
    triples = 0
    for mask in range(1, 32):
        pts = [i for i in range(5) if mask >> i & 1]
        for real in (True, False):
            cells = intervals(pts, real)
            dist = tags(cells, real)
            for i, j, k in product(range(len(pts)), repeat=3):
                need(required(i, j, k, dist, real) == explicit(cells, real, i, j, k)[0])
                triples += 1
    direct_cases = 0
    for a, b, c in product("OSX", repeat=3):
        for w in (-1, 0, 1):
            for force in (True, False) if full else (False,):
                tail = "OOOOSSSS" if force else "OS"
                rows = [q+tail for q in (a, b, c)]
                scores = (w,)+((1, 1, 1, 0)*2 if force else (0, 1))
                result = direct([0, 3, 7], rows, scores, True, (0, 1, 8, 9, 15), (1, 2, len(scores)))
                need(result['guard'] == force)
                direct_cases += 1
    miss = direct([0, 1], ["OX", "XX"], (0, 1), True, (0, 1), (1,))
    need(miss["profiles"][0][-1][0] == [None, True])
    witness = direct([0, 1], ["OSSOS", "SOSOO"], (-1, -1, -1, 0, 0), True, (0, 1), (1, 2))
    _, s, _, wins = witness["profiles"][1]
    need(Fraction(s[0]) > 0 and Fraction(wins[0][0][0]) < 0)
    return dict(endpoint_triples=triples, direct_cases=direct_cases+2,
                reversal=witness["profiles"])


def main():
    need(sha256((HERE/"double-plan.md").read_bytes()).hexdigest() ==
         "99f6134fae89b29a77a60af94d4a7119dda5c206d8074b156b6bbf7f920e2578")
    full = sys.argv[1:] == ["--full"]
    need(full or sys.argv[1:] in ([], ["--synthetic"]))
    out = dict(synthetic=synthetic(full), dwell=DWELL)
    if sys.argv[1:] == ["--synthetic"]:
        print(json.dumps(out, indent=2))
        return
    records, table, prior = map(read, ("features.json", "cells.json", "bounded.json"))
    for group, names in (("single", base["NEW"]), ("earlier", base["OLD"])):
        out[group] = {}
        for name in names:
            rec = records[name]
            labels = base["decode"](rec, table[name])
            pts = sorted(labels)
            out[group][name] = {}
            for q in ("10", "8"):
                scores = ["-0+".index(t)-1 for t in rec["scores"][q]]
                row = {}
                out[group][name][q] = row
                for domain in (("continuous", "grid") if full else ("continuous",)):
                    real = domain == "continuous"
                    points = pts if real else list(range(-500, 501, 100))
                    rows = [labels[max(t for t in pts if t <= x)] for x in points]
                    budgets = REAL if real else GRID
                    result = solve(points, rows, scores, real, budgets if full else (0,1), DWELL)
                    row[domain] = result
                    need(result["guard"])
                    for tag, s, missed, answers in result["profiles"]:
                        need(s and not missed)
                        if real:
                            ss = prior[group][name][q]["steps"]
                            need(s[0] == [x[1] for x in ss if 2*x[0] < tag][-1])
                        need(all(a and not b and Fraction(a[0]) <= Fraction(s[0]) for a,b in answers))
                if full:
                    print(name, q, result["evaluated"], file=sys.stderr, flush=True)
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
