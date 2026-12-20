"""Indexed mixed widths and two families sharing a single time shift.

All test inputs are integers. Equal endpoints retain their multiplicity.
The centre and shift optimization is over the reals.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, deque
from itertools import combinations_with_replacement, product
import json


def require(ok):
    if not ok:
        raise ArithmeticError("one-centre check failed")


def depth(intervals):
    # Include both endpoints, counting even the zero-width intervals.
    starts = sorted(l for l, _ in intervals)
    stops = sorted(r for _, r in intervals)
    return lambda x: bisect_right(starts, x) - bisect_left(stops, x)


def peak(intervals):
    heights = depth(intervals)
    return max((heights(l) for l, _ in intervals), default=0)


def scores(rows):
    """One profile representative per possible sum at an optimal centre."""
    states = {0: ()}
    for w, d, e in rows:
        states = {s + u: path + (u,) for s, path in states.items()
                  for u in range(w + 1) if e or u == w or u <= d}
    return {c: x for c, x in states.items() if all(w <= c for w, _, _ in rows)}


def construct(rows, chosen):
    remainder = sum(u for u, (_, _, e) in zip(chosen, rows) if e)
    radius = max((e for _, _, e in rows), default=0)
    pitch = 4 * radius + 1
    station = 0
    collection = []
    split = 0
    for (w, d, e), u in zip(rows, chosen):
        if e:
            u = min(w, remainder)
            remainder -= u
        if e and 0 < u < w:
            split += 1
            times = [-e] * u + [-3*e] * (w-u)
        else:
            times = [e] * u
        # Up to w leftover indices at one private site, others isolated.
        station += pitch
        times += [station] * min(w, w+d-len(times))
        while len(times) < w+d:
            station += pitch
            times.append(station)
        intervals = [(t-e, t+e) for t in times]
        require(len(times) == w+d and peak(intervals) == w and depth(intervals)(0) == u)
        collection.extend(intervals)
    require(split <= 1 and not remainder)
    require(depth(collection)(0) == peak(collection) == sum(chosen))
    return split


def mixed():
    # All sorted triples from the stated finite row list.
    forms = [(0, 0, 0), (0, 0, 1)]
    forms += list(product(range(1, 5), (0, 1), (0, 1, 3)))
    totals = Counter()
    for rows in combinations_with_replacement(forms, 3):
        targets = scores(rows)
        floor = max(w for w, _, _ in rows)
        ceiling = sum(w for w, _, _ in rows)
        require(min(targets) == floor and max(targets) == ceiling)
        totals["profiles"] += 1
        totals["gaps"] += len(targets) < ceiling - floor + 1
        for chosen in targets.values():
            totals["constructions"] += 1
            totals["divided"] += construct(rows, chosen)
    return dict(totals)


def sweep(A, B, L, U):
    """Maximize hits over a common centre z and translated time t=z-c.

    Inspect only centre candidates a_i and d_j+L. In the moving band
    [z-U,z-L], test t=z-U and the maximum depth of B at a start d_j.
    The deque stores (location, height) in increasing position and
    strictly decreasing height. Return score and a feasible (z,c).
    """
    if L > U or any(l > r for l, r in A + B):
        raise ValueError("empty interval")
    fixed, moving = depth(A), depth(B)
    centres = sorted([a for a, _ in A] + [d+L for d, _ in B])
    starts = sorted(d for d, _ in B)
    best = (0, 0, L)
    band = deque()
    k = 0
    for z in centres:
        while k < len(starts) and starts[k] <= z-L:
            d = starts[k]
            value = moving(d)
            while band and band[-1][1] <= value:
                band.pop()
            band.append((d, value))
            k += 1
        while band and band[0][0] < z-U:
            band.popleft()
        t = z-U
        hits = moving(t)
        if band and band[0][1] > hits:
            t, hits = band[0]
        total = fixed(z) + hits
        if total > best[0]:
            best = (total, z, z-t)
    return best


def pairwise(A, B, L, U):
    return (L <= U and all(a <= b for a, _ in A for _, b in A)
            and all(d <= e for d, _ in B for _, e in B)
            and all(a <= e+U and d+L <= b for a, b in A for d, e in B))


def clocks():
    # At integer endpoints each feasible subset admits an integer pair
    # (z,c). Compare against all shifts and their unconstrained depths.
    intervals = tuple(combinations_with_replacement(range(3), 2))
    rows = [t for n in range(4) for t in combinations_with_replacement(intervals, n)]
    totals = Counter()
    for A, B in product(rows, repeat=2):
        direct = {}
        for c in (-1, 0, 1):
            # Deliberately avoid the sweep's sorting and depth routines.
            # Every nonempty optimum has a witness at a lower endpoint.
            intervals_c = A + tuple((d+c, e+c) for d, e in B)
            direct[c] = max((sum(a <= z <= b for a, b in intervals_c)
                             for z, _ in intervals_c), default=0)
        for L, U in combinations_with_replacement((-1, 0, 1), 2):
            score, z, c = sweep(A, B, L, U)
            require(L <= c <= U)
            require(score == sum(a <= z <= b for a, b in A)
                    + sum(d+c <= z <= e+c for d, e in B))
            require(score == max(direct[s] for s in range(L, U+1)))
            require(pairwise(A, B, L, U) == (score == len(A) + len(B)))
            totals["profiles"] += 1
            totals["full_hits"] += score == len(A) + len(B)
            totals["shift_needed"] += L <= 0 <= U and score > direct[0]
    return dict(totals)


if __name__ == "__main__":
    print(json.dumps({"clock": clocks(), "mixed": mixed()}, indent=2, sort_keys=True))
