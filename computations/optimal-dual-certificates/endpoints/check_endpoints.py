"""Exact endpoint check for IntervalCertificates.Room.together (Python 3.11+).

Rows use zero-based indices and M x <= b(t) + w R. The active columns
of [M^T; w^T] determine all normalized optimal multipliers. At each end,
one nonzero minor shows nullity one. The two displayed solutions have
incomparable supports, so nonnegativity cuts the line exactly at them.
No numerical solver, Lean installation or external data is required.
"""
from fractions import Fraction as Q
import json


T = Q(47, 17)
LEFT, RIGHT = Q(-168, 17), Q(540, 17)
BASE = {0: 1, 7: 1, 12: 2, 15: 1, 19: 3, 20: 1}
LOW = {0: 4, 4: 1, 7: 5, 12: 6, 19: 10, 23: 1}
HIGH = {0: 1, 5: 1, 12: 1, 15: 2, 16: 1, 19: 2, 20: 2}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


def rows(t):
    """Yield the normal, right side, weight and derivative of the right side."""
    for j, bound in enumerate((10, 18, 20, 5, 7, 9)):
        for s in (-1, 1):
            yield tuple(s*int(i == j) for i in range(6)), bound, 0, 0
    # Centre at zero, weight, two auxiliary coefficients.
    data = ((4, 5, -3, 2), (0, 3, 3, 2), (4, 3, -1, 2), (-17, 1, -2, 1),
            (3, 1, 3, 1), (0, 3, 2, 2), (4, 3, 1, 1))
    for j, (d, q, a, b) in enumerate(data):
        normal = tuple(int(i == j % 3) for i in range(3)) + (-1, a, b)
        for s in (-1, 1):
            change = s if j in (2, 5) else 0
            yield tuple(s*x for x in normal), s*d + change*t, q, change


def det(matrix):
    """Laplace expansion, skipping zero entries of the first row."""
    if not matrix:
        return 1
    return sum((-1)**j * a * det([r[:j]+r[j+1:] for r in matrix[1:]])
               for j, a in enumerate(matrix[0]) if a)


def endpoint(t, alt, denom, slope):
    m, b, w, db = zip(*rows(t))
    x = (-10, Q(-234, 17), (170*t-1860)/177, 5, Q(62, 17), Q(137, 17))
    slacks = [b[i]+w[i]*T-dot(r, x) for i, r in enumerate(m)]
    require(len(slacks) == 26 and min(slacks) == 0, "infeasible witness")
    active = [i for i, h in enumerate(slacks) if h == 0]
    a, c = set(BASE), set(alt)
    require(len(active) == 8 and set(active) == a | c, "wrong active rows")
    require(a - c and c - a, "nonnegativity must cut off both extensions")
    require(len(a) == 6 and len(c) >= 6, "unexpected support")

    # Transpose the selected square minor to use one constraint per row.
    minor = active[:7]
    d = det([m[i]+(w[i],) for i in minor])
    require(d != 0, "missing rank witness")
    evidence = []
    for nums, den, derivative in ((BASE, 17, 0), (alt, denom, slope)):
        u = [Q(nums.get(i, 0), den) for i in range(26)]
        require(all(u[i] > 0 for i in nums), "nonpositive coefficient")
        require(all(dot(column, u) == 0 for column in zip(*m)), "imbalance")
        require(dot(w, u) == 1 and -dot(b, u) == T, "wrong value")
        require(-dot(db, u) == derivative, "wrong slope")
        evidence.append({"weights_on_active_rows": [str(u[i]) for i in active],
                         "support": sorted(nums), "score_slope": str(derivative)})
    return {"t": str(t), "primal": list(map(str, x)), "active": active,
            "minor_rows": minor, "minor_determinant": d,
            "dual_vertices": evidence, "support_sizes": sorted({len(a), len(c), 8}),
            "minimum_support": min(len(a), len(c))}


if __name__ == "__main__":
    results = [endpoint(LEFT, LOW, 43, Q(-1, 43)),
               endpoint(RIGHT, HIGH, 18, Q(1, 18))]
    print(json.dumps({"threshold": str(T), "endpoints": results}, indent=2))
