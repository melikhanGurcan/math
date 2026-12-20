"""Exhaustive certificate-size tests on ordered interval incidence patterns."""
from itertools import combinations_with_replacement
from math import comb
from collections import Counter
import json


def require(test, label):
    if not test:
        raise ValueError(label)


def patterns(n):
    # Each left-anchored window covers [i, r_i) in index order, ignoring
    # earlier ties. Left-anchoring at the first covered index dominates it.
    for right in combinations_with_replacement(range(1, n+1), n):
        if all(i < j for i, j in enumerate(right)):
            yield right


def price(right, k):
    # Suffix costs, reading from the rightmost index back to the first.
    cost = [0]*(len(right)+1)
    selected = 0
    for i in reversed(range(len(right))):
        cost[i] = min(cost[i+1]+1, cost[right[i]]+k)
        if cost[i] > cost[i+1]:
            selected |= 1 << i
    return cost[0], selected


def first_true(hi, predicate):
    lo = 0
    while lo < hi:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def check(right, counts):
    n = len(right)
    spans = [(1 << j)-(1 << i) for i, j in enumerate(right)]
    rows = []
    cost = [n]*(n+3)
    # Primal enumeration visits every subfamily of left-anchored windows.
    # The separate subset loop below uses the same bit width for path indices.
    for mask in range(1 << n):
        used = 0
        for i, block in enumerate(spans):
            if mask >> i & 1:
                used |= block
        j = mask.bit_count()
        cost[j] = min(cost[j], n-used.bit_count())
    for h in range(1, len(cost)):
        cost[h] = min(cost[h], cost[h-1])
    saved = [a-b for a, b in zip(cost, cost[1:])]

    def load(mask):
        return max(((mask & w).bit_count() for w in spans), default=0)

    profile = [(m.bit_count(), load(m)) for m in range(1 << n)]
    prices = []
    for k in range(n+1):
        paid, selected = price(right, k)
        largest = max(a for a, b in profile if b <= k)
        require(paid == largest == selected.bit_count() and load(selected) <= k,
                ("pricing", right, k))
        prices.append(paid)
    for h in range(n+2):
        tight = {(b, a) for a, b in profile if a == cost[h]+h*b}
        lo, hi = saved[h], saved[h-1] if h else saved[0]
        require(tight == {(k, cost[h]+h*k) for k in range(lo, hi+1)},
                ("spectrum", right, h))
        k = first_true(n, lambda j: prices[j]+h >= prices[j+1])
        require(k == lo and all((prices[j]+h < prices[j+1]) == (j < k)
                                for j in range(n)), ("threshold", right, h))
        paid, selected = price(right, k)
        require(load(selected) == k and
                paid == cost[h]+h*k == cost[h+1]+(h+1)*k,
                ("shared certificate", right, h))
        for d in range(cost[h]):
            shortest = min(a for a, b in profile if a > d+h*b)
            j = first_true(k, lambda u: prices[u] > d+h*u)
            _, kept = price(right, j)
            while kept.bit_count() > d+h*j+1:
                kept &= kept-1
            require(shortest == d+h*j+1 == kept.bit_count() and load(kept) == j,
                    ("strict refutation", right, h, d))
            counts["strict_budgets"] += 1
            counts["shorter_than_tight"] += int(shortest < paid)
        rows.append(dict(h=h, drops=cost[h], saving=k, sizes=sorted(a for b, a in tight)))
        counts["window_budgets"] += 1
        counts["multiple_sizes"] += int(len(tight) > 1)
    counts["patterns"] += 1
    counts["subsets_per_side"] += 1 << n
    return rows


def main():
    counts = Counter()
    by_length = []
    for n in range(9):
        before = counts["patterns"]
        for right in patterns(n):
            check(right, counts)
        by_length.append(counts["patterns"]-before)
        require(by_length[-1] == comb(2*n, n)//(n+1), ("pattern count", n))
    times = (0,)*4 + (3,)*3 + (6,)*2
    right = tuple(sum(y <= x+2 for y in times) for x in times)
    example = check(right, Counter())[:4]
    print(json.dumps(dict(grid=counts, by_length=by_length, example=example),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
