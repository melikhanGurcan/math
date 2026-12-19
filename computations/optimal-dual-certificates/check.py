"""Exact check of the three critical boxes in the 26-row interval system.

Run with Python 3.11+ and no dependencies. All indexing is zero-based.
A square linear system reconstructs a primal witness without using its
closed formula. The unused coordinate x2 is fixed by equating the slacks
of rows 16 and 23. This selects a different witness from the original
single-point example at delay 20. Active rows refer to this witness.

The witness is affine because the same invertible matrix is used throughout.
Thus vertex bounds on each row slack and the threshold extend to a box.
A matching nonnegative normalized dual attains the primal bound. Every
other such optimum is supported on the active rows by complementary
slackness. Exact elimination intersects this affine solution set with the
nonnegative orthant to recover all normalized dual optima. The extra
samples check the implementation and are not a substitute for affinity.
"""
from fractions import Fraction as Q
from itertools import product
import json


def need(ok, message):
    if not ok:
        raise ValueError(message)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def solve(matrix, rhs):
    """Return a particular solution, a kernel basis, and coefficient rank."""
    aug = [[Q(x) for x in row] + [Q(y)] for row, y in zip(matrix, rhs, strict=True)]
    n = len(aug[0]) - 1
    pivots = []
    for j in range(n):
        r = len(pivots)
        i = next((k for k in range(r, len(aug)) if aug[k][j]), None)
        if i is None:
            continue
        aug[r], aug[i] = aug[i], aug[r]
        aug[r] = [x / aug[r][j] for x in aug[r]]
        for k, row in enumerate(aug):
            if k != r and row[j]:
                aug[k] = [x-row[j]*y for x, y in zip(row, aug[r], strict=True)]
        pivots.append(j)
    need(all(row[-1] == 0 for row in aug[len(pivots):]), "inconsistent system")
    x = [Q(0)]*n
    for k, j in enumerate(pivots):
        x[j] = aug[k][-1]
    basis = []
    for j in range(n):
        if j not in pivots:
            v = [Q(0)]*n
            v[j] = Q(1)
            for k, col in enumerate(pivots):
                v[col] = -aug[k][j]
            basis.append(v)
    return x, basis, len(pivots)


# The rows use M x <= b + w R, lower sign first in each pair.
BOUNDS = (10, 18, 20, 5, 7, 9)
ALPHA = (-3, 3, -1, -2, 3, 2, 1)
BETA = (2, 2, 2, 1, 1, 2, 1)
CENTRES = (4, 0, 4, -17, 3, 0, 4)
WEIGHTS = (5, 3, 3, 1, 1, 3, 3)
FIXED = (0, 7, 12, 15, 19, 20)
SEVEN = FIXED + (24,)
ZERO = (Q(0),)*7


def rows(e):
    M, b, w = [], [], []
    for j, h in enumerate(BOUNDS):
        for sign in (-1, 1):
            M.append([sign*int(i == j) for i in range(6)])
            b.append(h)
            w.append(0)
    for j, d in enumerate(CENTRES):
        net = [int(i == j % 3) for i in range(3)] + [-1, ALPHA[j], BETA[j]]
        for sign in (-1, 1):
            M.append([sign*x for x in net])
            b.append(sign*(d+e[j]))
            w.append(WEIGHTS[j])
    return M, b, w


def primal(e):
    M, b, w = rows(e)
    aug = [row+[-weight] for row, weight in zip(M, w, strict=True)]
    mid = [x-y for x, y in zip(aug[16], aug[23], strict=True)]
    z, kernel, rank = solve([aug[i] for i in FIXED]+[mid],
                             [b[i] for i in FIXED]+[b[16]-b[23]])
    need(rank == 7 and not kernel, "witness rank")
    R = z[-1]
    need(R > 0 and 17*R == 47+2*e[0]-e[1]-3*e[3]+e[4], "threshold")
    slacks = [b[i]-dot(row, z) for i, row in enumerate(aug)]
    g = 1+e[0]+e[1]-2*e[3]-e[4]-e[6]
    need(slacks[24] == g and g >= 0, "row 24 slack")
    active = tuple(i for i, s in enumerate(slacks) if s == 0)
    need(min(slacks) >= 0 and active == (SEVEN if g == 0 else FIXED), "active set")
    return R, slacks, active


def combo(a, h):
    coeff = (a, a, 2*a+3*h, a+3*h, 3*a+4*h, a+3*h, h)
    sparse = dict(zip(SEVEN, coeff, strict=True))
    return tuple(sparse.get(i, Q(0)) for i in range(26))


SIX = combo(Q(1, 17), Q(0))
FIVE = combo(Q(0), Q(1, 34))


def check_dual(e, R, u):
    M, b, w = rows(e)
    need(min(u) >= 0, "dual sign")
    need(all(dot(u, col) == 0 for col in zip(*M)), "dual cancellation")
    need(dot(u, w) == 1, "dual normalization")
    need(-dot(u, b) == R, "dual gap")


def face(active):
    """Recover all endpoints without specifying their weights."""
    M, _, w = rows(ZERO)
    system = list(zip(*(M[i] for i in active)))
    _, _, normal_rank = solve(system, [0]*6)
    system.append([w[i] for i in active])
    u, basis, rank = solve(system, [0]*6+[1])
    need((normal_rank, rank) == (5, 6), "active ranks")
    if not basis:
        endpoints = [u]
    else:
        need(len(basis) == 1, "unexpected dimension")
        v = basis[0]
        lo = max(-x/y for x, y in zip(u, v) if y > 0)
        hi = min(-x/y for x, y in zip(u, v) if y < 0)
        need(lo < hi, "collapsed segment")
        endpoints = [[x+t*y for x, y in zip(u, v)] for t in (lo, hi)]
    whole = set()
    for edge in endpoints:
        need(min(edge) >= 0, "infeasible endpoint")
        row = dict(zip(active, edge, strict=True))
        whole.add(tuple(row.get(i, Q(0)) for i in range(26)))
    need(whole == ({SIX, FIVE} if active == SEVEN else {SIX}), "endpoint mismatch")
    return sorted(whole)


FACES = {active: face(active) for active in (FIXED, SEVEN)}


def point(e):
    R, slacks, active = primal(e)
    for u in FACES[active]:
        check_dual(e, R, u)
    supports = sorted(sum(x > 0 for x in u) for u in FACES[active])
    if active == SEVEN:
        mid = tuple((x+y)/2 for x, y in zip(SIX, FIVE))
        check_dual(e, R, mid)
        need(supports == [5, 6] and sum(x > 0 for x in mid) == 7, "segment supports")
    else:
        need(supports == [6], "singleton support")
    return R, slacks, active


def box(c, radius, expected_floor):
    # Smallest radius at which the affine slack g can reach zero.
    need(radius*(c[0]+c[1]+2*c[3]+c[4]+c[6]) == 1, "critical radius")
    widths = tuple(radius*x for x in c)
    corners = list(product(*[(-h, h) if h else (Q(0),) for h in widths]))
    results = [point(e) for e in corners]
    mins = [min(s[i] for _, s, _ in results) for i in range(26)]
    floor = min(mins[i] for i in range(26) if i not in SEVEN)
    need(floor == expected_floor and mins[24] == 0, "minimum slack")
    extra = {tuple(x/2 for x in e) for e in corners}
    if widths[2] and widths[5]:
        # Interior points of the critical face, including its centre.
        for x, y in product((-1, 0, 1), repeat=2):
            extra.add(tuple(a*b for a, b in zip(widths, (-1, -1, Q(x, 2), 1, 1, Q(y, 2), 1))))
    report = dict(scales=c, radius=str(radius), corners=len(corners),
                  segment_corners=sum(a == SEVEN for _, _, a in results),
                  smallest_other_slack=str(floor), minimum_threshold=str(min(z[0] for z in results)),
                  row_slack_minima=list(map(str, mins)))
    return report, set(corners), extra


def controls():
    e = (Q(0),)*3+(Q(1, 2),)+(Q(0),)*3
    r = Q(91, 34)
    jobs = [
        ("dual normalization", lambda: check_dual(e, r, tuple(2*x for x in FIVE))),
        ("dual sign", lambda: check_dual(e, r, tuple(2*x-y for x, y in zip(FIVE, SIX)))),
        ("dual gap", lambda: check_dual(ZERO, Q(47, 17), FIVE)),
        ("dual cancellation", lambda: check_dual(ZERO, Q(47, 17), (Q(0),)+SIX[1:])),
        ("row 24 slack", lambda: primal(tuple(Q(101, 100)*x for x in e))),
    ]
    for expected, job in jobs:
        try:
            job()
        except ValueError as err:
            need(str(err) == expected, "unrelated failure")
        else:
            raise ValueError("negative control accepted")
    return [label for label, _ in jobs]


def main():
    boxes, corners, extra = [], set(), {ZERO}
    for c, radius, floor in [((1,)*7, Q(1, 6), Q(14, 51)),
                              (WEIGHTS, Q(1, 14), Q(73, 238)),
                              ((0, 0, 0, 1, 0, 0, 0), Q(1, 2), Q(35, 68))]:
        row, vertices, samples = box(c, radius, floor)
        boxes.append(row)
        corners.update(vertices)
        extra.update(samples)
    need(len(corners) == 258 and len(extra) == 277 and not corners & extra, "distinct points")
    segments = sum(row["segment_corners"] for row in boxes)
    segments += sum(point(e)[2] == SEVEN for e in sorted(extra))
    need(segments == 27, "segment count")
    return dict(corners=len(corners), additional_points=len(extra), boxes=boxes,
                unique_points=len(corners | extra), singleton_cases=len(corners | extra)-segments,
                segment_cases=segments, witness_rank=7, active_normal_rank=5, normalized_rank=6,
                endpoints_on_seven_rows=[[str(u[i]) for i in SEVEN] for u in FACES[SEVEN]],
                columns=SEVEN, rejected=controls())


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
