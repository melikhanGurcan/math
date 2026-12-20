"""Solve a weighted clock problem by clearing one middle slope per failure.

Rows are (lower, upper, slope, weight). Inputs are integers or Fractions.
The return tuple has the format checked by verify in check.py. A trace stores
(middle slope, old radius, new radius, attaining key). None for the slope
marks the initial endpoint batch. None for the radius means no finite fit.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "check.py"))
scan = runpy.run_path(str(HERE.parent / "shared-centers" / "triples.py"))["scan"]
need = base["need"]


def select(values, k):
    """Zero-based order statistic by groups of five. Keep duplicate values."""
    while len(values) > 25:
        medians = []
        for start in range(0, len(values), 5):
            block = sorted(values[start:start+5])
            medians.append(block[len(block)//2])
        mid = select(medians, len(medians)//2)
        low = [x for x in values if x < mid]
        if k < len(low):
            values = low
            continue
        high = [x for x in values if x > mid]
        if k < len(values)-len(high):
            return mid
        k -= len(values)-len(high)
        values = high
    return sorted(values)[k]


def excess(sides, r):
    return sum(max(h-v*r for h, v, _ in lines) for lines in sides)


def prune(sides, audit=None):
    """Keep one line per side with the same strict failure set over all reals.

    An optional audit hook receives the old and new sides, the threshold
    (None for a purely parallel pass) and the direction of the retained ray.
    """
    while sum(map(len, sides)) > 2:
        keep = [[], []]
        crossings = []
        for side, lines in enumerate(sides):
            for j in range(1, len(lines), 2):
                low, high = lines[j-1:j+1]
                if low[1] == high[1]:
                    keep[side].append(max(low, high))
                    continue
                if low[1] > high[1]:
                    low, high = high, low
                r = Q(high[0]-low[0], high[1]-low[1])
                crossings.append((r, side, low, high))
            if len(lines) % 2:
                keep[side].append(lines[-1])
        trial = right = None
        if crossings:
            trial = select([c[0] for c in crossings], len(crossings)//2)
            right = excess(sides, trial) > 0
            for t, side, low, high in crossings:
                if right and t <= trial:
                    keep[side].append(low)
                elif not right and t >= trial:
                    keep[side].append(high)
                else:
                    keep[side].extend((low, high))
        before, after = sum(map(len, sides)), sum(map(len, keep))
        need(4*(before-after) >= before-2 and after < before and all(keep))
        if audit is not None:
            audit(sides, keep, trial, right)
        sides = keep
    return sides[0][0], sides[1][0]


def orientation(rows, j, kind, audit=None):
    """All strictly ordered triples with one fixed middle row and orientation."""
    a, b, s, w = rows[j]
    sides = [[], []]
    for i, (e, f, u, v) in enumerate(rows):
        if u == s:
            continue
        gap = abs(u-s)
        h = a-f if kind == "upper" else e-b
        sides[int(u > s)].append((Q(h, gap), Q(w+v, gap), i))
    if not all(sides) or excess(sides, 0) <= 0:
        return Q(0), ("zero",)
    (h, v, i), (k, t, l) = prune(sides, audit)
    need(h+k > 0)
    return (Q(h+k, v+t) if v+t else None), (kind, i, j, l)


def solve(rows, left, right, trace=None, audit=None):
    base["data"](rows, left, right)
    order = sorted(range(len(rows)), key=lambda i: rows[i][2])
    groups = {}
    for j in order:
        groups.setdefault(rows[j][2], []).append(j)
    used = set()
    edge = False
    r, key = Q(0), ("zero",)
    while True:
        shifted = [(rows[j][2], rows[j][0]-rows[j][3]*r,
                    rows[j][1]+rows[j][3]*r) for j in order]
        fit, bad, _, _ = scan(shifted, left, right)
        if fit is not None:
            return r, *fit, key
        start = r
        mid = None
        if len(bad) < 3:
            need(not edge and not used)
            edge = True
            for i, j in product(order, repeat=2):
                test = ("edge", i, j)
                d, v = base["line"](rows, left, right, test)
                if d > v*r:
                    key = test
                    if v == 0:
                        r = None
                        break
                    r = Q(d, v)
        else:
            # The scan reports its conflicting triple in strict slope order.
            i, j, k = [order[pos] for pos in bad]
            mid = rows[j][2]
            need(rows[i][2] < mid < rows[k][2] and mid not in used)
            used.add(mid)
            for centre, direction in product(groups[mid], ("upper", "lower")):
                val, test = orientation(rows, centre, direction, audit)
                if val is None:
                    r, key = None, test
                    break
                if val > r:
                    r, key = val, test
        if trace is not None:
            trace.append((mid, start, r, key))
        if r is None:
            return None, None, None, key
        need(r > start)
