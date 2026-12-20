"""Three exact clock rules. The last one settles both batches per conflict."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
edge = runpy.run_path(str(ROOT/"fast-edges.py"))
pivot = runpy.run_path(str(ROOT/"pivot.py"))
scan, need, line = (pivot[k] for k in ("scan", "need", "line"))


def pair(rows, left, right, start, key, anchor):
    p, q = anchor
    low, high = rows[p][2], rows[q][2]
    r = start
    for i, (_, _, slope, _) in enumerate(rows):
        if slope < low:
            test = ("upper", i, p, q)
        elif slope > high:
            test = ("lower", p, q, i)
        else:
            continue
        d, t = line(rows, left, right, test)
        if d > r*t:
            if t == 0:
                return None, test
            r, key = Q(d, t), test
    return r, key


def worst(rows, mid, kind, r):
    """Maximize a normalized violation, with ties resolved by input order."""
    p, q = r.numerator, r.denominator
    upper = kind == "upper"
    j = None
    for i, (a, b, s, w) in enumerate(rows):
        if s != mid:
            continue
        val = q*(a if upper else -b) - p*w
        if j is None or val > centre:
            centre, j = val, i
    side = [None, None]
    for i, (a, b, s, w) in enumerate(rows):
        if s == mid:
            continue
        k = int(s > mid)
        v = centre + q*(-b if upper else a) - p*w
        g = abs(s-mid)
        old = side[k]
        if old is None or v*old[1] > old[0]*g:
            side[k] = (v, g, i)
    return kind, side[0][2], j, side[1][2]


def group(rows, left, right, start, key, mid):
    r = start
    for kind in ("upper", "lower"):
        last = None
        while True:
            test = worst(rows, mid, kind, r)
            d, t = line(rows, left, right, test)
            if d <= r*t:
                break
            _, i, j, k = test
            scale = (mid-rows[i][2])*(rows[k][2]-mid)
            need(last is None or t*last[1] < last[0]*scale)
            if not t:
                return None, test
            last = t, scale
            r, key = Q(d, t), test
    return r, key


def solve(rule, rows, left, right, trace=None):
    need(rule in ("pair", "group", "both"))
    r, key = edge["advance"](rows, left, right)
    order = sorted(range(len(rows)), key=lambda i:rows[i][2])
    marked, processed = set(), set()
    while r is not None:
        p, q = r.numerator, r.denominator
        scaled = [(rows[i][2], q*rows[i][0]-p*rows[i][3],
                   q*rows[i][1]+p*rows[i][3]) for i in order]
        fit, bad, anchor, _ = scan(scaled, q*left, q*right)
        if fit is not None:
            return r, Q(fit[0], q), Q(fit[1], q), key
        need(len(bad) == 3)
        mid = scaled[bad[1]][0]
        active = tuple(order[i] for i in anchor)
        options = []
        if rule != "group":
            need(active not in marked)
            marked.add(active)
            options.append(pair(rows, left, right, r, key, active))
        if rule != "pair":
            need(mid not in processed)
            processed.add(mid)
            options.append(group(rows, left, right, r, key, mid))
        need(all(v is None or v > r for v, _ in options))
        r, key = max(options, key=lambda item:(item[0] is None, item[0]))
        if trace is not None:
            trace.append((mid, active, r, key))
    return None, None, None, key
