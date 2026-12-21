"""Exact finite checks for integral charges and simultaneous heights."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt
from fractions import Fraction
import json


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def upward(n):
    """The two slices at the last coordinate are nested upward families."""
    if n == 0:
        return [frozenset(), frozenset({0})]
    lower = upward(n - 1)
    bit = 1 << (n - 1)
    return [a.union(x + bit for x in b) for a in lower for b in lower if a <= b]


def profile(choices, prices, fixed=0):
    result = {}
    for size, subset in choices:
        cost = sum(prices[k] for k in subset)
        if size + fixed not in result or cost < result[size + fixed]:
            result[size + fixed] = cost
    return result


def floors(table):
    """Primal costs for each feasible floor, including zero."""
    vals = [table[max(table)]] * (max(table) + 1)
    for j in range(len(vals) - 2, -1, -1):
        vals[j] = min(vals[j + 1], table.get(j, vals[j + 1]))
    return vals


def unit():
    fam = [f for f in upward(4) if f]
    check(len(set(fam)) == len(fam) == 167, "upward family count")
    counts = []
    for K in (1, 3):
        trials = 0
        for family in fam:
            choices = [(s.bit_count(), tuple(k for k in range(4) if s >> k & 1))
                       for s in family]
            for prices in product((-2, 0, K), repeat=4):
                table = profile(choices, prices)
                a = min(table.values())
                b = min(c - K * k for k, c in table.items())
                for j, value in enumerate(floors(table)):
                    check(value == max(a, b + j * K), "two supporting prices")
                    trials += 1
        counts.append([K, trials])
    # Two elements available only as a pair. Their two lines have
    # average 1 at every price and tie at price 1.
    bad = {0: 0, 2: 2}
    check(floors(bad)[1] == 2 and min(c + 1-k for k, c in bad.items()) == 1,
          "missing upward closure")
    return {"families": len(fam), "by_positive_cost": counts}


def cycle_choices(p, d):
    """Run bipartite augmentations for each subgraph of an even cycle."""
    fixed = [(u, u) for u in range(d)]
    free = [(u, u) for u in range(d, p)] + [(u, (u + 1) % p) for u in range(p)]

    def perfect(indices):
        adj = [[] for _ in range(p)]
        for u, v in fixed + [free[k] for k in indices]:
            adj[u].append(v)
        matching = {}

        def cover(u, seen):
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    if v not in matching or cover(matching[v], seen):
                        matching[v] = u
                        return True
            return False

        return all(cover(u, set()) for u in range(p))

    selected = []
    for size in range(len(free) + 1):
        for ind in combinations(range(len(free)), size):
            if perfect(ind):
                selected.append((size, ind))
    return 1 << len(free), selected


def support(table, p, d):
    """Test the chord independently of how its input costs were generated."""
    change = table[p + d] - table[p]
    if change <= 0:
        return None
    for x, value in table.items():
        if x not in (p, p + d) and d * (value - table[p]) <= (x - p) * change:
            return None
    # p and p+d tie, and give opposite weak slope signs throughout.
    P = floors(table)
    return [(d * P[p+i] - d * table[p] - i * change, P[p+i],
             d * table[p] + i * change) for i in range(1, d)]


def single(p, d, i, C):
    q = p - d

    def value(z):
        return i * min((d - i) * z, q * (C - z))

    best, u = max((value(z), z) for z in range(C + 1))
    m = q * C // (p - i)
    check(best == max(value(m), value(m+1)), "integer neighbors")
    check((best * (p-i) == q * i * (d-i) * C) == (q*C % (p-i) == 0),
          "continuous equality")
    left = max(q*C, (p-i)*u) - (p-i)*u
    prices = [C]*q + [u]*i
    for _ in range(p-i):
        extra = min(left, C-u)
        prices.append(u + extra)
        left -= extra
    check(not left and 0 < u < C, "tail allocation")
    return best, prices


def pairs(p, d, C, choices, goals):
    """Search separate price multisets on both alternating classes."""
    q = p - d
    proposals = {}
    for i, k in combinations(range(1, d), 2):
        proposals[i, k] = [u for u in range(1, C)
                           if (d-i)*(u-1) <= q*(C-u) <= (d-k)*u]
    expected = {pair for pair in proposals if proposals[pair]}
    observed = set()
    checked = supported = 0
    all_at_once = False
    for A in combinations_with_replacement(range(1, C+1), q):
        for B in combinations_with_replacement(range(1, C+1), p):
            checked += 1
            data = support(profile(choices, A+B, d), p, d)
            if data is None:
                continue
            supported += 1
            check(all(row[0] <= goal for row, goal in zip(data, goals)), "price bound")
            hits = [i for i, row in enumerate(data, 1) if row[0] == goals[i-1]]
            if hits:
                check(hits == list(range(hits[0], hits[-1]+1)), "missing middle peak")
            all_at_once |= len(hits) == d-1
            observed.update(combinations(hits, 2))
    check(observed == expected, "joint criterion")
    whole = (q, C) == (1, 2) or (d == 3 and (q, C) in ((1, 4), (2, 3)))
    check(all_at_once == whole, "full run")
    for (i, k), candidates in proposals.items():
        for u in candidates:
            data = support(profile(choices, (C,)*q + (u,)*p, d), p, d)
            check(data and all(data[h-1][0] == goals[h-1] for h in range(i, k+1)),
                  "constant cycle")
    return checked, supported, len(proposals), len(expected), int(whole)


def cycles():
    raw = feasible = scored = trials = positive = 0
    panel = [0] * 5
    examples = []
    for p in range(3, 9):
        for d in range(2, p):
            total, choices = cycle_choices(p, d)
            raw += total
            feasible += len(choices)
            for C in range(2, 10):
                goals = []
                for i in range(1, d):
                    best, prices = single(p, d, i, C)
                    goals.append(best)
                    data = support(profile(choices, prices, d), p, d)
                    check(data is not None, "adjacent endpoints")
                    gap, primal, dual = data[i-1]
                    check(gap == best and primal + (-dual)//d == best//d, "rounded height")
                    positive += int(best >= d)
                    trials += 1
                    scored += len(choices)
                    if (p, d, C) in ((3, 2, 2), (5, 4, 2), (8, 5, 5)):
                        examples.append([p, d, i, C, primal, dual, gap, gap//d])
                if p <= 7 and d >= 3 and C <= 5:
                    panel = [a + b for a, b in zip(panel, pairs(p, d, C, choices, goals))]
    return {"subgraphs": raw, "feasible": feasible, "scored": scored,
            "targets": trials, "rounded_positive": positive, "examples": examples,
            "multisets": panel[0], "supported_multisets": panel[1],
            "pairs": panel[2], "jointly_sharp": panel[3], "whole_runs": panel[4]}


def scale():
    # Rational intervals for f(sqrt((C-u)/C)). The square factor
    # is exact. Only (1-t)/(1+t) needs the root enclosure.
    N = 10**18
    values = []
    winners = []
    for C in range(2, 201):
        intervals = []
        for u in range(1, C):
            w = C-u
            t = isqrt(w*N*N//C)
            lo = Fraction(w*(N-t-1), C*(N+t+1))
            hi = Fraction(w*(N-t), C*(N+t))
            intervals.append((lo, hi, u))
        lo, hi, u = max(intervals)
        check(all(z == u or b < lo for _, b, z in intervals), "unique largest interval")
        m = (isqrt(5*C*C)-C)//2
        check(u in (m, m+1), "golden neighbors")
        check(isqrt(C*(C-u))**2 != C*(C-u), "irrational winner")
        winners.append(u)
        if C <= 6:
            values.append([C, u, str(lo), str(hi)])
    check(Fraction(values[1][2]) > Fraction(values[2][3]), "drop from three to four")
    rational = 0
    for B in range(2, 301):
        for A in range(1, B):
            if gcd(A, B) != 1:
                continue
            g = B*B-A*B-A*A
            w = A*A + (1 if g > 0 else -1)
            # Compare q²(1-q)/(1+q) with the rational f(A/B)
            # by isolating sqrt(w) and checking both signs before squaring.
            h = A*A*(B-A)
            left = B*(w*(B+A)-h)
            right = w*(B+A)+h
            check(g and 0 < w < B*B and left > 0 and right > 0 and
                  left*left > w*right*right, "rational improvement")
            rational += 1
    return {"rational_steps": rational, "winners": winners, "bounds": values}


if __name__ == "__main__":
    print(json.dumps({"unit": unit(), "cycles": cycles(), "scale": scale()},
                     indent=2, sort_keys=True))
