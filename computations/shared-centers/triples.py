"""Earliest common clock or a short, indexed conflict. Exact rational inputs.

Rows are (slope, lower intercept, upper intercept). Positive answers carry
a clock and centre. Negative answers carry the indices of incompatible rows.
The shift box is part of every query, including conflict checks.
"""

from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations_with_replacement, groupby
import json


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


def scan(rows, left, right):
    """Return (witness or None, conflict, final pivot, number of raises)."""
    if any(type(x) not in (int, Q) for r in rows for x in r) or any(
            type(x) not in (int, Q) for x in (left, right)):
        raise ValueError("exact integers or Fractions required")
    if left > right:
        return None, (), (), 0
    for i, (_, a, b) in enumerate(rows):
        if a > b:
            return None, (i,), (), 0
    if not rows:
        return (left, 0), (), (), 0

    def lo(i, t):
        m, a, _ = rows[i]
        return a + m*t

    def hi(i, t):
        m, _, b = rows[i]
        return b + m*t

    def slope(i):
        return rows[i][0]

    def switch(i, j):
        return Q(rows[i][1] - rows[j][1], slope(j) - slope(i))

    ordered = sorted(range(len(rows)), key=slope)
    groups = []
    top = bottom = None
    for _, members in groupby(ordered, slope):
        members = tuple(members)
        u = max(members, key=lambda i: rows[i][1])
        v = min(members, key=lambda i: rows[i][2])
        if rows[u][1] > rows[v][2]:
            return None, (u, v), (), 0
        if top is not None and lo(top, right) > hi(v, right):
            return None, (top, v), (), 0
        if bottom is not None and lo(u, left) > hi(bottom, left):
            return None, (u, bottom), (), 0
        if top is None or lo(u, right) > lo(top, right):
            top = u
        if bottom is None or hi(v, left) < hi(bottom, left):
            bottom = v
        groups.append((u, v))

    hull = deque()
    x, pivot, raises = left, (), 0

    def trim():
        while len(hull) > 1 and lo(hull[0], x) <= lo(hull[1], x):
            hull.popleft()

    for u, v in groups:
        while hull and lo(hull[0], x) > hi(v, x):
            p = hull[0]
            x = Q(rows[p][1] - rows[v][2], slope(v) - slope(p))
            pivot = (p, v)
            raises += 1
            trim()
        while len(hull) > 1 and switch(hull[-2], hull[-1]) >= switch(hull[-1], u):
            hull.pop()
        hull.append(u)
        trim()
    need(raises <= max(0, 2*len(groups)-3), "raise bound")
    need(x <= right, "pair test lost the clock box")
    if not pivot:
        return (x, lo(hull[0], x)), (), (), raises
    p, q = pivot
    z = lo(p, x)
    for u, v in groups:
        if slope(u) < slope(p) and hi(v, x) < z:
            return None, (v, p, q), pivot, raises
        if slope(u) > slope(q) and lo(u, x) > z:
            return None, (p, q, u), pivot, raises
    return (x, z), (), pivot, raises


def reference(rows, left, right):
    """Check intersections at all possible leftmost events without grouping."""
    if left > right:
        return None
    events = {left}
    for m, a, _ in rows:
        for n, _, b in rows:
            if m != n:
                t = Q(a-b, n-m)
                if left <= t <= right:
                    events.add(t)
    for t in sorted(events):
        z = max((a+m*t for m, a, _ in rows), default=0)
        if all(z <= b+m*t for m, _, b in rows):
            return t, z
    return None


def check_certificate(rows, left, right, witness, conflict):
    if witness is not None:
        x, z = witness
        return (not conflict and left <= x <= right and
                all(a + m*x <= z <= b + m*x for m, a, b in rows))
    if (len(conflict) > 3 or len(set(conflict)) != len(conflict) or
            any(type(i) is not int or not 0 <= i < len(rows) for i in conflict)):
        return False
    block = [rows[i] for i in conflict]
    return (reference(block, left, right) is None and all(
        reference(block[:j] + block[j+1:], left, right) is not None
        for j in range(len(block))))


def exercise(rows, left, right, stats):
    w, conflict, pivot, raises = scan(rows, left, right)
    need(w == reference(rows, left, right), "different earliest witness")
    need(check_certificate(rows, left, right, w, conflict), "invalid certificate")
    stats["queries"] += 1
    stats["raises"] += raises
    if w is not None:
        stats["common"] += 1
    else:
        stats["failed_" + str(len(conflict))] += 1
    if pivot:
        p, q = pivot
        mp, a, _ = rows[p]
        mq, _, b = rows[q]
        x = Q(a-b, mq-mp)
        need(left < x <= right and mp < mq, "pivot")
        if w is not None:
            need(w == (x, a+mp*x), "tight pair")
        else:
            need(len(conflict) == 3 and set(pivot).issubset(conflict), "missing pivot")
        # Test every tie, even a pair discarded by the envelope.
        anchors = 0
        for i, (u, d, _) in enumerate(rows):
            for j, (v, _, e) in enumerate(rows):
                if u >= v or d+u*x != e+v*x:
                    continue
                anchors += 1
                z = d+u*x
                for m, l, r in rows:
                    if u <= m <= v:
                        need(l + m*x <= z <= r + m*x, "interior failure")
                    else:
                        stats["exterior_tests"] += 1
                        good = reference((rows[i], rows[j], (m,l,r)), left, right)
                        need((good is not None) == (l+m*x <= z <= r+m*x), "missed triple")
        need(anchors > 0, "no anchor")
        stats["tied_pivots"] += int(anchors > 1)


def example():
    rows = [(0, -1, 1), (1, 2, 4), (2, -1, 1)]
    w, block, pivot, steps = scan(rows, -1, 1)
    need((w, block, pivot, steps) == (None, (0,1,2), (1,2), 1), "example")
    return dict(conflict=block, pivot=pivot, raises=steps)


def main():
    stats = Counter()
    forms = [(m,a,b) for m in (-1,0,1,2)
             for a,b in [(-1,-1),(-1,1),(0,0),(1,1)]]
    for n in range(5):
        for rows in combinations_with_replacement(forms, n):
            for left, right in [(-1,1), (0,0), (-1,0)]:
                exercise(rows, left, right, stats)

    extra = Counter()
    for rows in [(), ((2,1,0),), ((0,-1,1),(1,2,4),(2,-1,1))]:
        for box in [(1,0), (-1,1)]:
            exercise(rows, *box, extra)
    for i in range(160):
        # Unordered fractional data with both coincident and distinct slopes.
        rows = [((j*5+i) % (i % 7+2), Q((i*j+3*j+j*j) % 19 - 8, 3),
                 Q((i + 2*j) % 11, 4)) for j in range(1+i%11)]
        rows = [(Q(m,3),d-w,d+w) for m,d,w in rows]
        exercise(rows, Q(-5,4), Q(8,3), extra)
    for i in range(80):
        slopes = [(j*7) % 13 - 6 for j in range(3+i%10)]
        rows = [(m, Q((m*i+5) % 7 - 5,3), Q((m*m+2*i) % 5 + 1,3))
                for m in slopes]
        exercise([ (m,min(a,b),max(a,b)) for m,a,b in rows ], -2, 2, extra)

    sharp = {}
    for g in (*range(2, 31), 64, 257, 1024):
        rows = [(i,-i*i,Q(1,2)-i*i) for i in range(g)]
        w, conflict, _, raises = scan(rows, 0, 2*g)
        need(raises == 2*g-3, "strict-raise equality")
        need(check_certificate(rows, 0, 2*g, w, conflict), "sharp example")
        if g in (2,3,4,30,64,257,1024):
            sharp[g] = raises
    wrong = [((0,1), None), ((0,1,1), None), ((0,1,3), None),
             ((), (0,0)), ((), (1,3)), ((), (2,0))]
    for block, w in wrong:
        need(not check_certificate([(0,-1,1),(1,2,4),(2,-1,1)],-1,1,w,block),
             "corruption not rejected")
    try:
        scan([(0.,1,1)], 0, 1)
    except ValueError:
        pass
    else:
        raise ArithmeticError("inexact input")
    return dict(example=example(), enumeration=dict(stats), additional=dict(extra),
                sharp_tests=32, sharp=sharp, corruptions_rejected=len(wrong))


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
