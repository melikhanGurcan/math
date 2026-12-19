"""Exact tests for hidden labels and freely placed residual windows.
Run with Python 3.11 or later. No input files or external packages.
"""
from bisect import bisect_left
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def require(test, msg):
    if not test:
        raise ValueError(msg)


def subsets(mask):
    m = mask
    while m:
        yield m
        m = (m - 1) & mask
    yield 0


def join(items):
    ans = 0
    for i in items:
        ans |= i
    return ans


def catalogue(n, edges):
    # Direct enumeration uses the exact occupied set, including hidden labels.
    universe = (1 << n) - 1
    selections = set()
    matching = [0]*(universe + 1)
    for subset in subsets((1 << len(edges))-1):
        hits = join(e for i, e in enumerate(edges) if subset >> i & 1)
        q = subset.bit_count()
        selections.add((hits, q))
    for r in range(1, universe+1):
        x = r & -r
        rest = r ^ x
        matching[r] = max([matching[rest]] +
                          [1+matching[r ^ e] for e in edges if e & x and not e & ~r])
    induced = [tuple(e for e in edges if not e & ~u) for u in range(universe+1)]
    full = list(map(join, induced))

    def solve(v, w, b, c, a=universe, z=universe):
        direct = {q for hits, q in selections
                  if not (v | w) & ~hits and not hits & ~(a | v)
                  and not hits & ~(z | w) and (hits & ~v).bit_count() <= b
                  and (hits & ~w).bit_count() <= c}
        # Reduce the unequal observations to one mandatory set and one budget.
        r = v | w
        rem = min(b-(w & ~v).bit_count(), c-(v & ~w).bit_count())
        low = r.bit_count() - matching[r]
        high = -1
        if not (w & ~(a | v) or v & ~(z | w)):
            for h in subsets((a & z) & ~r):
                if h.bit_count() <= rem and not r & ~full[h | r]:
                    high = max(high, len(induced[h | r]))
        interval = set(range(low, high+1))
        require(direct == interval, ("catalogue", edges, v, w, b, c, a, z))
        return direct
    return solve


def registered():
    all_edges = tuple((1 << x) | (1 << y) for x, y in combinations(range(4), 2))
    cases = valid = wide = 0
    for g in range(64):
        run = catalogue(4, tuple(e for i, e in enumerate(all_edges) if g >> i & 1))
        for v, w, b, c, (x, y) in product(range(16), range(16), range(3), range(3),
                                          ((15, 15), (7, 14))):
            ans = run(v, w, b, c, x, y)
            cases += 1
            valid += bool(ans)
            wide += len(ans) > 1
    require(cases == 64*16*16*3*3*2, "graph grid")
    match = catalogue(6, (3, 12, 48))
    star = catalogue(6, (3, 5, 9, 17, 33))
    cases6 = {}
    for key, left, right, b, c in (
        ("silent centre", 62, 62, 1, 1),
        ("different absent labels", 62, 61, 1, 1),
        ("end pair visible", 3, 3, 2, 2),
        ("no allowance", 62, 62, 0, 0)):
        cases6[key] = sorted(match(left, right, b, c) | star(left, right, b, c))
    require(cases6["silent centre"] == [3, 5] and
            cases6["different absent labels"] == [3, 5], "two groups")
    return dict(graphs=64, cases=cases, nonempty=valid, nonsingleton=wide, examples=cases6)


def find_price(first, h):
    """Find an integer maximizer by discrete concavity, without the drop table."""
    def value(k):
        a = [0]
        for j in first:
            a.append(min(a[-1]+1, a[j]+k))
        return a[-1]-h*k
    lo, hi = 0, len(first)
    while lo < hi:
        mid = (lo+hi)//2
        if value(mid+1) > value(mid):
            lo = mid+1
        else:
            hi = mid
    return value(lo)


def residual(t, width):
    """Compare unions, prefix recurrence, all dual subsets and threshold prices."""
    n = len(t)
    span = [sum(1 << i for i, z in enumerate(t) if x <= z <= x+width) for x in t]
    masks = set(span)
    # Every nonempty interval can be moved to start at its first covered point.
    unions = {0}
    brute = []
    for h in range(n+1):
        brute.append(n-max(map(int.bit_count, unions)))
        unions |= {u | w for w in masks for u in unions}
    # Use prefixes ending with a right-anchored covering interval.
    first = [bisect_left(t, x-width) for x in t]
    cost = list(range(n+1))
    dp = [n]
    for h in range(1, n+1):
        nxt = [0]
        for j in first:
            nxt.append(min(nxt[-1]+1, cost[j]))
        cost = nxt
        dp.append(cost[-1])
    require(dp == brute, ("prefix", t, width))
    # Dual subset search treats repeated arrivals as separate indices.
    profile = [0]*(n+1)
    for p in range(1 << n):
        load = max(((p & w).bit_count() for w in masks), default=0)
        profile[load] = max(profile[load], p.bit_count())
    for k in range(1, n+1):
        profile[k] = max(profile[k], profile[k-1])
    for k in range(n+1):
        price = [0]
        witness = 0
        for i, j in enumerate(first):
            price.append(min(price[-1]+1, price[j]+k))
            if price[-1] > price[-2]:
                witness |= 1 << i
        require(price[-1] == profile[k] == witness.bit_count() and
                all((witness & w).bit_count() <= k for w in masks), "price")
    for h, dropped in enumerate(dp):
        require(find_price(first, h) == dropped, ("price search", t, width, h))
        slope = dropped - (dp[h+1] if h < n else 0)
        require(0 <= slope <= n and profile[slope]-h*slope == dropped ==
                max(x-h*k for k, x in enumerate(profile)), ("dual", t, width, h))
    return dp


def arbitrary():
    cases = states = packs = 0
    for n in range(8):
        for t in combinations_with_replacement(range(7), n):
            for width in (0, 1, 2, 4):
                residual(t, width)
                cases += 1
                states += n+1
                packs += 1 << n
    require(cases == 4*comb(14, 7), "time grid")
    examples = {"0,0,3,3": residual((0, 0, 3, 3), 2),
                "0,1,2,3,4,5": residual(tuple(range(6)), 2)}
    return dict(records_by_width=cases, budgets=states, subsets=packs, width_two=examples)


def separated():
    # Ordinary times 16,32,64, sole edge 01, show only isolated label 2.
    # The direct path fits label 2. The remaining echo is outside the grid.
    x, wall, clock, emission = 22, 60, 0, 42
    marks = (16, 32, 64)
    require(wall == marks[-1]-marks[0]+12 and
            x == (wall-(marks[1]-marks[0]))//2, "separated geometry")
    actual = [[emission+x-y+clock*y, emission+wall-x-y+clock*y] for y in (0, 1)]
    require(all(a == 64-y and all(abs(b-(t-y)) > 1 for t in marks)
                for y, (a, b) in enumerate(actual)), "real witness")
    require(not catalogue(3, (3,))(4, 4, 1, 1), "registered rejection")
    return dict(indexed=[], free=[1], paths=actual, wall=wall,
                clock=clock, emission=emission, site=x)


if __name__ == "__main__":
    print(json.dumps(dict(indexed=registered(), free=arbitrary(), strict=separated()),
                     sort_keys=True, indent=2))
