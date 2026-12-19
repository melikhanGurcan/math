"""Exact checks for the conditioned 26-row delay problem. Python 3.11+."""
import ast
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Read literals from the original problem, without invoking its search or output.
source = Path(__file__).resolve().parents[1] / "full-delay-axis" / "profile.py"
data = {a.targets[0].id: ast.literal_eval(a.value)
        for a in ast.parse(source.read_text(encoding="utf-8")).body
        if isinstance(a, ast.Assign) and isinstance(a.targets[0], ast.Name)
        and a.targets[0].id in ("N", "D", "H", "W", "J")}
N, D, H, W, J = (data[k] for k in ("N", "D", "H", "W", "J"))
require(len(N) == len(W) == len(H) == len(D) == 13 and J == 9, "model")
M = tuple(tuple(s*x for x in row) for row in N for s in (-1, 1))
P = (6, 23, 16, 24, 19)
T = ((1, 0), (1, 2), (-1, 1), (-1, -1), (1, -2))
free = (3, 4)
full = tuple(range(6))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def rhs(i, t):
    j = i//2
    return H[j] + (-1)**(i+1)*(D[j] - (t if j == J else 0))


def weight(i):
    return W[i//2]


def obstruction():
    units = tuple(tuple(int(i == j) for j in full) for i in full)
    probes = (units[1], units[2], tuple(a+b for a, b in zip(units[0], units[3])),
              units[0], units[4], units[5])
    parts = [set(i for i, v in enumerate(N) if dot(v, x)) for x in probes]
    unseen = set(range(len(N)))
    blocks = []
    for touched in parts:
        block = unseen & touched
        require(1 <= len(block) <= 3, "probe size")
        blocks.append(sorted(block))
        unseen -= touched
    require(not unseen, "probe coverage")
    hist = Counter()
    for k in range(1, len(N)+1):
        for subset in combinations(range(len(N)), k):
            z = next(len(u.intersection(subset)) for u in parts if u.intersection(subset))
            require(z <= 3, "probe counterexample")
            hist[z] += 1
    require(sum(hist.values()) == 8191, "subset count")
    return dict(new_indices=blocks, first_probe_support=dict(sorted(hist.items())))


def witness(r, s, y):
    return (Q(1, 3)-5*r-s, y, -Q(7, 3)-r-2*s, -5, 2*r-Q(4, 3), s)


def slacks(r, s, y):
    x = witness(r, s, y)
    return tuple(rhs(i, 10*r-5) + r*weight(i) - dot(v, x) for i, v in enumerate(M))


def identities():
    # Each difference is affine in (r,s,y). Test an affine basis.
    for r, s, y in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
        g = slacks(r, s, y)
        require(all(g[i] == 0 for i in P), "five equalities")
        require(g[12] == s+Q(16, 3)-6*r and g[13] == 16*r-Q(16, 3)-s,
                "bounds from pair 6")
        require(g[14]+g[21] == 3+4*r+s and g[15]+g[20] == 4*r-3-s,
                "bounds from pairs 7 and 10")
        require(g[13]+g[14]+g[21] == 20*(r-Q(7, 60)), "left bound")
        require(g[12]+g[15]+g[20] == 2*(Q(7, 6)-r), "right bound")
    require(tuple(M[i][3:5] for i in P) == tuple((-a, b) for a, b in T), "projection")
    require(tuple(map(weight, P)) == (0, 3, 3, 3, 1), "weights")


def verify(u, columns, x, r):
    require(all(a > 0 for a in u.values()), "sign")
    require(sum(weight(i)*a for i, a in u.items()) == 1, "normalization")
    require(all(sum(M[i][j]*a for i, a in u.items()) == 0 for j in columns),
            "cancellation")
    fixed = set(full).difference(columns)
    score = sum(a*(sum(M[i][j]*x[j] for j in fixed)-rhs(i, 10*r-5))
                for i, a in u.items())
    require(score == r, "score")


def det(i, j):
    a, b = M[i][3:5]
    c, d = M[j][3:5]
    return a*d-b*c


def minimal(active):
    for i in active:
        require(abs(M[i][3]) == 1, "first free column")
    for i, j in combinations(active, 2):
        if det(i, j) == 0 and M[i][3] != M[j][3]:
            yield {i: 1, j: 1}
    for i, j, k in combinations(active, 3):
        v = (det(j, k), det(k, i), det(i, j))
        if min(v) > 0 or max(v) < 0:
            yield dict(zip((i, j, k), map(abs, v), strict=True))


def rank(rows):
    # Exact row reduction using multiples of prior vectors.
    basis = {}
    for row in rows:
        v = list(row)
        for j, a in sorted(basis.items()):
            v = [a[j]*x-v[j]*y for x, y in zip(v, a, strict=True)]
        if any(v):
            basis[next(i for i, x in enumerate(v) if x)] = v
    return len(basis)


def projections():
    choices = []
    for k in range(7):
        for cols in combinations(full, k):
            rows = [tuple(M[i][j] for j in cols) for i in P]
            if rank(rows) == 2 and all(rank(pair) == 2 for pair in combinations(rows, 2)):
                choices.append(cols)
    require(choices == [(3, 4), (1, 3, 4)], "coordinate projections")
    return choices


def point(r, s, y, extra, counts):
    x = witness(r, s, y)
    g = slacks(r, s, y)
    active = tuple(i for i, d in enumerate(g) if d == 0)
    require(min(g) >= 0 and set(active) == set(P).union(extra), "primal")
    verify({i: Q(1, 10) for i in P[1:]}, full, x, r)
    require(rank(M[i] for i in P) == 4, "unrestricted rank")
    rays, sizes = [], Counter()
    for v in minimal(active):
        z = sum(weight(i)*a for i, a in v.items())
        require(z > 0, "zero weight ray")
        u = {i: Q(a, z) for i, a in v.items()}
        verify(u, free, x, r)
        if not extra:
            verify(u, (1, 3, 4), x, r)
        rays.append(dict(rows=list(v), weights=list(map(str, u.values()))))
        sizes[len(v)] += 1
    require(sizes == counts, "minimal supports")
    return dict(t=str(10*r-5), radius=str(r), x=list(map(str, x)), tight=list(active),
                other_min_slack=str(min(d for d in g if d > 0)),
                counts=dict(sorted(sizes.items())), minimal=rays)


def check():
    identities()
    left = point(Q(7, 60), -Q(52, 15), Q(293, 60), (13, 14, 21), {2: 1, 3: 16})
    right = point(Q(7, 6), Q(5, 3), -Q(47, 6), (12, 15, 20), {2: 1, 3: 17})
    require(set(left["tight"]) & set(right["tight"]) == set(P), "interior")
    mid = point(Q(1), Q(5, 6), -Q(23, 4), (), {3: 5})
    # A valid conditioned triple fails when only one fixed column is restored.
    x = tuple(map(Q, mid["x"]))
    triple = {6: Q(1, 7), 16: Q(2, 7), 19: Q(1, 7)}
    verify(triple, free, x, 1)
    try:
        verify(triple, free+(0,), x, 1)
    except ValueError as e:
        require(str(e) == "cancellation", "unexpected rejection")
    else:
        raise ValueError("invalid transfer")
    return dict(obstruction=obstruction(), ordered_rows=P, possible_free_sets=projections(),
                extra_column_rejection="cancellation", left=left,
                interior_example=mid, right=right)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, allow_nan=False))
