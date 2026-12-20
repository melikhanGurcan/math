"""Exact weighted clock repair by batches. Input format and reader from check.py."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "check.py"))
scan = runpy.run_path(str(HERE.parent / "shared-centers" / "triples.py"))["scan"]
need, data, line = (base[n] for n in ("need", "data", "line"))


def solve(rows, left, right, trace=None):
    """Return (radius, clock, time, comparison), or a permanent obstruction.

    A trace, if supplied, receives the successive strict jumps and any
    terminal obstruction. Indices always refer to the caller's row order.
    """
    data(rows, left, right)
    order = sorted(range(len(rows)), key=lambda i: rows[i][2])
    seen = set()
    edges_checked = False
    r, key = Q(0), ("zero",)
    while True:
        # Rows in slope order, including ties. The fixed-radius scan returns
        # the earliest clock or a conflict, and if needed an attaining pair.
        shifted = [(rows[i][2], rows[i][0]-rows[i][3]*r, rows[i][1]+rows[i][3]*r)
                   for i in order]
        fit, bad, anchor, _ = scan(shifted, left, right)
        if fit is not None:
            return r, *fit, key
        if len(bad) <= 2:
            need(not edges_checked and not seen)
            edges_checked = True
            batch = (("edge", i, j) for i, j in product(range(len(rows)), repeat=2))
            pivot = ()
        else:
            p, q = pivot = tuple(order[j] for j in anchor)
            need(pivot not in seen)
            seen.add(pivot)
            # Only one orientation is needed on each side.
            batch = (("upper", i, p, q) if s < rows[p][2] else ("lower", p, q, i)
                     for i, (_, _, s, _) in enumerate(rows)
                     if s < rows[p][2] or s > rows[q][2])
        start = r
        size = 0
        for trial in batch:
            size += 1
            d, t = line(rows, left, right, trial)
            if d > t*r:
                if t == 0:
                    if trace is not None:
                        trace.append((pivot, size, start, None, trial))
                    return None, None, None, trial
                r, key = Q(d, t), trial
        need(r > start)
        if trace is not None:
            trace.append((pivot, size, start, r, key))
