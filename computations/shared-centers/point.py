"""Exact zero-radius histograms and constructive checks with spare slots."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
import json


def require(ok):
    if not ok:
        raise ArithmeticError("spectrum mismatch")


def histograms(n, m, last=None):
    """Enumerate unlabelled time columns, omitting all-zero columns."""
    if n == m == 0:
        yield ()
        return
    for x in range(n + 1):
        for y in range(m + 1):
            if (not x and not y) or (last and (x, y) > last):
                continue
            for rest in histograms(n - x, m - y, (x, y)):
                yield ((x, y),) + rest


def top(weights, h):
    return sum(sorted(weights, reverse=True)[:h])


def guarantee(W, h):
    level = (max(W) // h) * h
    return level + min(h, sum(max(0, w - level) for w in W))


def exact(limit):
    counts = Counter()
    for n in range(limit + 1):
        for m in range(n, limit + 1):
            observed = defaultdict(set)
            for s in histograms(n, m):
                counts["histograms"] += 1
                for h in range(1, 5):
                    a = top([x for x, y in s], h)
                    b = top([y for x, y in s], h)
                    c = top([x + y for x, y in s], h)
                    observed[h, a, b].add(a + b - c)
            for h, a, b in observed:
                lo = min(max(0, 2*a - n), max(0, 2*b - m)) if h == 1 else 0
                hi = a + b - guarantee([a, b], h)
                target = {0}.union(range(lo, hi + 1))
                require(target == observed[h, a, b])
                counts["profiles"] += 1
                counts["gaps"] += len(target) < hi + 1
                counts["one_centre"] += h == 1
                counts["scores"] += len(target)
    return dict(counts)


def stabbed(intervals, h):
    # Exact optimum using the first right endpoint or skipping its interval.
    if not intervals or h == 0:
        return 0
    c = min(r for l, r in intervals)
    j = next(i for i, (_, r) in enumerate(intervals) if r == c)
    rest = tuple((l, r) for l, r in intervals if l > c)
    return max(stabbed(intervals[:j] + intervals[j+1:], h),
               len(intervals) - len(rest) + stabbed(rest, h - 1))


def constructive():
    # Station pitch 8. Radii include several zeros in every nontrivial test.
    counts = Counter()
    for h in range(2, 5):
        for W in combinations_with_replacement(range(7), 3):
            shifts = [0, 0, 2]
            main = [[(j+1)*8 + (i+1)*64 for j in range(h)] for i in range(3)]
            boxes = [[j for j in range(h) for _ in range(w//h + (j < w % h))]
                     for w in W]
            extra = [[320+32*i, 328+32*i] if w >= h else []
                     for i, w in enumerate(W)]
            seen = set()
            previous = None

            def test():
                nonlocal previous
                records = []
                for i, w in enumerate(W):
                    t = [main[i][j] for j in boxes[i]] + extra[i]
                    require(top(Counter(t).values(), h) == w)
                    records.extend(t)
                c = top(Counter(records).values(), h)
                require(previous is None or abs(previous-c) <= 1)
                if sum(W) <= 5:
                    intervals = tuple((x - e, x + e) for i, e in enumerate(shifts)
                                      for x in ([main[i][j] for j in boxes[i]] + extra[i]))
                    require(stabbed(intervals, h) == c)
                    counts["independent_interval_checks"] += 1
                previous = c
                seen.add(c)
                counts["configurations"] += 1

            test()
            require(previous == guarantee(W, h))
            for i in range(3):
                for j in range(h):
                    moving = [u for u, k in enumerate(boxes[i]) if k == j][1:]
                    for u in moving:
                        boxes[i][u] = (j+1) % h
                        test()
                    main[i][j] = (j+1)*8
                    test()
                    for u in moving:
                        boxes[i][u] = j
                        test()
            require(seen == set(range(guarantee(W, h), sum(W)+1)))
            counts["profiles"] += 1
    return dict(counts)


if __name__ == "__main__":
    print(json.dumps({"two_rows": exact(9), "three_rows": constructive()},
                     sort_keys=True, indent=2))
