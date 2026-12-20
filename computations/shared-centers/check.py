"""Exact comparisons of interval stabbing, two quotas and coupling losses."""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json


def require(v):
    if not v:
        raise ArithmeticError("counterexample to the stated comparison")


def pareto(scores):
    best = []
    for a, b in sorted(set(scores)):
        if not best or best[-1][1] > b:
            best.append((a, b))
    return tuple(best)


@lru_cache(None)
def recurrence(events, h):
    if not events:
        return ((0, 0),)
    r, _, side = events[0]
    costs = [(x + (side == 0), y + (side == 1))
             for x, y in recurrence(events[1:], h)]
    if h:
        costs.extend(recurrence(tuple(e for e in events if e[1] > r), h - 1))
    return pareto(costs)


def direct(events, h):
    # Right endpoints are integers. Enumerate all h-element sets on the grid.
    # Unused centres can be added freely in this comparison.
    def cost(centres):
        x = y = 0
        for r, l, side in events:
            if not any(l <= c <= r for c in centres):
                x += side == 0
                y += side == 1
        return x, y
    return pareto(cost(c) for c in combinations(range(3), h))


def all_prices_pass(front, d, e):
    # For infeasible integer quotas, every nonnegative weighted test passes
    # iff a chord of the staircase reaches the southwest quota rectangle.
    return any((y - e) * (a - d) <= (e - b) * (d - x)
               for x, y in front if x < d and y > e
               for a, b in front if a > d and b < e)


def minimum_joint(weights, h):
    if not h:
        return 0
    level = max(weights) // h * h
    return level + min(h, sum(max(0, w - level) for w in weights))


def intervals():
    # Sorted in right endpoint order, then left endpoint, then colour.
    kinds = [(r, l, y) for r in range(3) for l in range(r + 1) for y in range(2)]
    counts = Counter()
    smallest = {}
    for n in range(6):
        for events in combinations_with_replacement(kinds, n):
            m = sum(i[2] == 0 for i in events)
            for h in range(4):
                front = direct(events, h)
                require(recurrence(events, h) == front)
                counts["frontiers"] += 1
                da, db = front[0][0], front[-1][1]
                pooled = min(x + y for x, y in front)
                if pooled > da + db:
                    counts["incompatible"] += 1
                    smallest.setdefault("incompatible", n)
                require((pooled == da + db) == ((da, db) in front))
                require(n - pooled >= minimum_joint([m - da, n - m - db], h))
                for d in range(m + 1):
                    for e in range(n - m + 1):
                        counts["quotas"] += 1
                        if any(x <= d and y <= e for x, y in front):
                            continue
                        if d >= da and e >= db and d + e >= pooled:
                            counts["false_pooled"] += 1
                            smallest.setdefault("false_pooled", n)
                            if all_prices_pass(front, d, e):
                                counts["false_all_prices"] += 1
                                smallest.setdefault("false_all_prices", n)
    require(smallest == {"incompatible": 2, "false_pooled": 3, "false_all_prices": 4})
    return dict(counts), smallest


def coverage(times, h):
    # Independently optimize by anchoring a unit interval at the last hit.
    t = sorted(times)
    prev = [bisect_left(t, x - 1) for x in t]
    dp = [0] * (len(t) + 1)
    for _ in range(h):
        row = [0]
        for i, j in enumerate(prev, 1):
            row.append(max(row[-1], dp[j] + i - j))
        dp = row
    return dp[-1]


def losses(weights, h):
    r = len(weights)
    pitch = 2 * r + 1
    times = []
    moves = []
    for y, w in enumerate(weights):
        row = []
        for j in range(h):
            n = w // h + int(j < w % h)
            idx = range(len(row), len(row) + n)
            row.extend([j * pitch + 2 * y] * n)
            for _ in range(2 * y):
                moves.extend((y, i) for i in idx)
        if w >= h:
            row.extend([pitch * h + 4 * y, pitch * h + 4 * y + 2])
        times.append(row)
        require(coverage(row, h) == w)
    total = sum(weights)
    ceiling = total - minimum_joint(weights, h)
    if len(weights) == 2:
        a, b = weights
        q = h * (a // h)
        require(ceiling == max(q, min(a, total - q - h)))
    gap = total - coverage(sum(times, []), h)
    require(gap == ceiling)
    seen = {gap}
    for y, i in moves:
        times[y][i] -= 1
        require(coverage(times[y], h) == weights[y])
        g = total - coverage(sum(times, []), h)
        require(abs(gap - g) <= 1)
        gap = g
        seen.add(g)
    require(gap == 0 and seen == set(range(ceiling + 1)))
    return len(moves), len(seen)


def spectrum():
    counts = Counter()
    for h in range(1, 5):
        for r in range(1, 5):
            for weights in combinations_with_replacement(range(7), r):
                steps, size = losses(weights, h)
                counts["profiles"] += 1
                counts["moves"] += steps
                counts["gap_values_by_profile"] += size
    return dict(counts)


if __name__ == "__main__":
    data, minima = intervals()
    print(json.dumps(dict(intervals=data, least_size=minima, spectrum=spectrum()),
                     indent=2, sort_keys=True))
