"""Finite checks for runs of strict floor gaps, using exact arithmetic."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from random import Random


def require(test, label):
    if not test:
        raise ValueError(label)


def options(n, fixed, free, charges):
    """Enumerate supersets and find matching sizes by vertex deletion."""
    edges = fixed + free
    require(len(free) == len(charges) and len(set(edges)) == len(edges), "edge set")
    require(all(0 <= u < v < n for u, v in edges), "simple graph")
    end = [(1 << u) | (1 << v) for u, v in edges]
    touches = [sum(1 << i for i, uv in enumerate(end) if uv >> u & 1)
               for u in range(n)]

    @cache
    def rank(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        u = edges[i][0]
        incident = mask & touches[u]
        omit = mask ^ incident
        best = rank(omit)
        while incident:
            bit = incident & -incident
            incident ^= bit
            a, b = edges[bit.bit_length()-1]
            v = a if a != u else b
            best = max(best, 1 + rank(omit & ~touches[v]))
        return best

    base = (1 << len(fixed))-1
    result = []
    for bits in range(1 << len(free)):
        mask = base | bits << len(fixed)
        labels = sum(bool(msk & mask) for msk in touches)
        cost = sum(c for i, c in enumerate(charges) if bits >> i & 1)
        result.append((mask.bit_count(), cost, rank(mask), labels, bits))
    rank.cache_clear()
    return result


def envelope(table, last):
    """Generate [floor minimum, price numerator, denominator, scaled dual]."""
    rates = {(0, 1)}
    for x, y in combinations(sorted(table), 2):
        if table[y] >= table[x]:
            a = Fraction(table[y]-table[x], y-x)
            rates.add((a.numerator, a.denominator))
    lines = [(min(d*c-a*x for x, c in table.items()), a, d) for a, d in rates]
    rows = []
    for j in range(last+1):
        z, a, d = max(lines, key=lambda line: (Fraction(line[0]+line[1]*j, line[2]),
                                               -line[1], -line[2]))
        c = min(c for x, c in table.items() if x >= j)
        rows.append([c, a, d, z+a*j])
    return rows


def inspect(table, last, rows):
    """Read each price without computing intersections of candidate lines."""
    require(len(rows) == last + 1, "incomplete")
    strict = []
    for j, row in enumerate(rows):
        require(len(row) == 4 and all(type(v) is int for v in row), "types")
        cost, a, d, score = row
        require(a >= 0 and d > 0, "bad price")
        require(cost == min(v for s, v in table.items() if s >= j), "floor minimum")
        tied = []
        for s, val in table.items():
            chk = d*val + a*(j-s)
            require(score <= chk, "relaxation")
            if score == chk:
                tied.append(s)
        # A tie at sizes bracketing j upper-bounds the value at every price.
        # At zero a minimizing size at least j suffices.
        require(tied and max(tied) >= j and (a == 0 or min(tied) <= j), "support")
        require(score <= d*cost, "weak duality")
        if score < d*cost:
            strict.append(j)
    return strict


def intervals(ids):
    runs = []
    for j in ids:
        if runs and runs[-1][1]+1 == j:
            runs[-1][1] = j
        else:
            runs.append([j, j])
    return runs


def query(n, graphs, r, t, stats):
    _, _, high, covered, _ = graphs[-1]
    require(0 <= r <= high and 0 <= t <= covered and
            (t <= 2*r+1 or high == r), "quota")
    p = r + max(0, t-2*r)
    table = {}
    for s, c, rank, labels, _ in graphs:
        if rank >= r and labels >= t:
            table[s] = min(c, table.get(s, c))
    last = graphs[-1][0]
    require(set(table) == set(range(min(table), last+1)), "size interval")
    rows = envelope(table, last)
    strict = inspect(table, last, rows)
    runs = intervals(strict)
    for lo, hi in runs:
        m = hi-lo+1
        require(m+2 <= p and m+1 <= r and p+m+2 <= last, "core or rank")
        require(2*m+3 <= n and 2*m+4 <= last, "resource bounds")
    stats.update(queries=1, floors=last+1, strict=len(strict), runs=len(runs),
                 small_core=int(p <= 2), low_rank=int(r <= 1), saturated=int(high == r),
                 multiple_runs=int(len(runs) >= 2))
    return table, rows, runs


def small(stats):
    for n in range(1, 5):
        complete = list(combinations(range(n), 2))
        for code in product(range(3), repeat=len(complete)):
            fixed = [e for e, v in zip(complete, code) if v == 1]
            free = [e for e, v in zip(complete, code) if v == 2]
            charges = [(3*u+5*v+1) % 7 - 2 for u, v in free]
            graphs = options(n, fixed, free, charges)
            _, _, high, covered, _ = graphs[-1]
            for r in range(high+1):
                for t in range(covered+1):
                    if t <= 2*r+1 or high == r:
                        _, _, runs = query(n, graphs, r, t, stats)
                        require(not runs, "four labels")


def larger(stats):
    rng = Random(3125937)
    for n in range(5, 12):
        pool = list(combinations(range(n), 2))
        for h in range(64):
            edges = rng.sample(pool, rng.randint(5, min(12, len(pool))))
            f = rng.randint(0, len(edges)-4)
            w = [rng.randint(-4, 11) for _ in edges[f:]]
            graphs = options(n, edges[:f], edges[f:], w)
            _, _, high, covered, _ = graphs[-1]
            r = high if h % 2 == 0 else rng.randrange(high+1)
            limit = covered if high == r else min(2*r+1, covered)
            t = limit if h % 3 == 0 else rng.randrange(limit+1)
            query(n, graphs, r, t, stats)


def family(m, odd):
    p = m+2
    if odd:
        n = 2*m+3
        fixed = [(0, 2*m)] + [(2*i+1, 2*i+2) for i in range(m)]
        free = [(2*m+1, 2*m+2), (2*m, 2*m+2)] + [(2*i, 2*i+1) for i in range(m+1)]
    else:
        n = 2*p
        fixed = [(2*i, 2*i+1) for i in range(1, p)]
        free = [(0, 1), (0, n-1)] + [(2*i+1, 2*i+2) for i in range(p-1)]
    return n, fixed, free, [p+1]+[2]*p


def test_family(m, odd, stats):
    n, fixed, free, costs = family(m, odd)
    graphs = options(n, fixed, free, costs)
    p = m + 2
    r = n//2
    for _, _, rank, labels, mask in graphs:
        actual = rank >= r and labels >= n
        require(actual == (mask & 1 == 1 or mask == (1 << (p+1))-2), "shape")
    table, rows, runs = query(n, graphs, r, n, stats)
    require(runs == ([[p+1, 2*p-2]] if m else []), "full run")
    delta = []
    for d in range(p):
        v, _, den, b = rows[p+d]
        require(v == min(p+1+2*d, 2*p) and b == den*(p+1+d), "primal and dual")
        require(den*v-b == den*min(d, p-1-d), "gap")
        delta.append(min(d, p-1-d))
    require(rows[2*p][0] == 3*p+1, "last floor")
    return dict(labels=n, edges=len(free)+len(fixed), p=p, r=r, graphs=len(graphs),
                runs=runs, gaps=delta, dual_records=rows[p:]), table, rows


def reject(table, rows):
    tests = []
    for idx, col, new in [(6, 0, 12), (6, 1, -1), (6, 2, 0), (6, 3, 0),
                          (6, 3, 100), (6, 2, True), (6, 1, 2)]:
        bad = deepcopy(rows)
        bad[idx][col] = new
        tests.append(bad)
    tests.append(rows[:-1])
    one_sided = deepcopy(rows)
    one_sided[6] = [rows[6][0], 0, 1, min(table.values())]
    tests.append(one_sided)
    reasons = []
    for bad in tests:
        try:
            inspect(table, len(rows)-1, bad)
        except ValueError as exc:
            reasons.append(str(exc))
        else:
            raise ValueError("corrupt record accepted")
    return reasons


def sharp():
    """Check every prescribed position of the sharp-height construction."""
    counts = Counter()
    tested = []
    for p in range(3, 8):
        n = 2*p
        A = [(2*i, 2*i+1) for i in range(p)]
        B = [(0, n-1)] + [(2*i+1, 2*i+2) for i in range(p-1)]
        for d in range(2, p):
            fixed, free = A[:d], A[d:] + B
            for s in range(1, d):
                cap = p-s
                charges = [cap]*(p-d) + [p-d]*p
                graphs = options(n, fixed, free, charges)
                _, rows, runs = query(n, graphs, p, n, counts)
                require(runs == [[p+1, p+d-1]], "height run")
                primal, a, den, scaled = rows[p+s]
                require(primal == p*(p-d) and a*d == den*(p-d)*s, "cycle price")
                delta = Fraction(primal*den-scaled, den)
                require(delta*d == (p-d)*s*(d-s), "attained height")
                for h in range(1, d):
                    c, _, q, z = rows[p+h]
                    require(d*(p-h)*(c*q-z) <= (p-d)*h*(d-h)*cap*q, "height limit")
                tested.append([p, d, s, len(graphs), primal, a, den, str(delta)])
    return dict(counts=counts, subgraphs=sum(r[3] for r in tested), tests=tested)


def two_components():
    """A single floor sweep can contain two separate strict runs."""
    n, e, f, w = family(1, True)
    k, g, h, v = family(2, True)
    fixed = e + [(n+i, n+j) for i, j in g]
    free = f + [(n+i, n+j) for i, j in h]
    graphs = options(n+k, fixed, free, w+[8*x for x in v])
    _, rows, runs = query(n+k, graphs, n//2+k//2, n+k, Counter())
    require(runs == [[8, 8], [11, 12]], "two separated runs")
    return dict(labels=n+k, runs=runs, records=rows)


def fibonacci():
    """Use the proved formula only. No large graph is enumerated here."""
    points = []
    s, d = 1, 2
    for _ in range(14):
        p = d+s
        ratio = Fraction((p-d)*s*(d-s), p*d*(p-s))
        # The positive root of z^2 + 11z - 1 is the sharp constant.
        require(ratio > 0 and ratio**2+11*ratio < 1, "strict ceiling")
        points.append([p, d, s, str(ratio)])
        s, d = d, p
    return points


def main():
    a, b, d = Counter(), Counter(), Counter()
    small(a)
    larger(b)
    odd, even = [], []
    for m in range(1, 11):
        report, table, rows = test_family(m, True, d)
        if m == 3:
            negative = reject(table, rows)
        odd.append(report)
    for m in range(11):
        even.append(test_family(m, False, d)[0])
    return dict(small=a, larger=b, families=d, odd=odd, even=even, rejected=negative,
                height=sharp(), combined=two_components(), ratios=fibonacci())


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
