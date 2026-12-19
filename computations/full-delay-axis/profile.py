"""Exact one-parameter profile of the 26-row system. Python 3.11+, no dependencies."""
from fractions import Fraction as Q
from itertools import combinations
import json


# Positive normals in the order of the pairs of rows in sharedRows.
# Row 2j is the negative normal and 2j+1 is the positive one.
N = (
    (1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0),
    (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1),
    (1, 0, 0, -1, -3, 2), (0, 1, 0, -1, 3, 2), (0, 0, 1, -1, -1, 2),
    (1, 0, 0, -1, -2, 1), (0, 1, 0, -1, 3, 1), (0, 0, 1, -1, 2, 2), (1, 0, 0, -1, 1, 1),
)
W = (0, 0, 0, 0, 0, 0, 5, 3, 3, 1, 1, 3, 3)
H = (10, 18, 20, 5, 7, 9, 0, 0, 0, 0, 0, 0, 0)
D = (0, 0, 0, 0, 0, 0, 4, 0, 4, 3, 3, 0, 4)
J = 9  # Only d_9(t) = 3-t varies.
M = tuple(tuple(s*x for x in n) for n in N for s in (-1, 1))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def rhs(i, t):
    j = i//2
    return H[j] + (1 if i%2 else -1)*(D[j]-(t if j == J else 0))


def reduce_rows(matrix, n):
    """Gauss-Jordan reduction on n columns, retaining any extra columns."""
    a = [list(map(Q, r)) for r in matrix]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        a[k] = [x/a[k][j] for x in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [x-row[j]*y for x, y in zip(row, a[k], strict=True)]
        pivots.append(j)
    return a, pivots


def circuits():
    """Extend only independent sets. Stop at their first dependence."""
    def descend(I, start):
        for j in range(start, len(N)):
            K = I + (j,)
            a, p = reduce_rows(zip(*(N[i] for i in K)), len(K))
            if len(p) == len(K):
                yield from descend(K, j+1)
                continue
            require(p == list(range(len(I))), 'nonindependent prefix')
            v = tuple(-row[-1] for row in a[:len(p)]) + (Q(1),)
            if all(v):
                yield K, v
    yield from descend((), 0)


def verify_dual(u, line):
    require(all(v > 0 for v in u.values()), 'dual sign')
    require(sum(W[i//2]*v for i, v in u.items()) == 1, 'normalization')
    for k in range(6):
        require(sum(M[i][k]*v for i, v in u.items()) == 0, 'cancellation')
    for t in (0, 1):
        require(-sum(rhs(i, t)*v for i, v in u.items()) == line[0]*t+line[1], 'score')


def candidates():
    out = {}
    for I, v in circuits():
        q = sum(abs(x)*W[i] for i, x in zip(I, v, strict=True))
        require(q > 0, 'hard-only circuit')
        for sign in (-1, 1):
            z = {i: sign*x/q for i, x in zip(I, v, strict=True)}
            u = {2*i+int(x > 0): abs(x) for i, x in z.items()}
            slope = z.get(J, Q(0))
            intercept = -sum(D[i]*x + H[i]*abs(x) for i, x in z.items())
            line = slope, intercept
            verify_dual(u, line)
            out.setdefault(line, []).append(u)
    return out


def hull(candidates):
    """Keep lines with positive-length winning intervals. Find isolated ties later."""
    best = {}
    for m, b in candidates:
        best[m] = max(b, best.get(m, b))
    pieces, cuts = [], []
    for m, b in sorted(best.items()):
        while pieces:
            p, q = pieces[-1]
            t = (q-b)/(m-p)
            if not cuts or t > cuts[-1]:
                cuts.append(t)
                break
            pieces.pop()
            cuts.pop()
        pieces.append((m, b))
    return pieces, cuts


def at(t, lines):
    r = max(m*t+b for m, b in lines)
    return r, [(s, u) for s in sorted(lines) if s[0]*t+s[1] == r for u in lines[s]]


def support_sizes(vertices):
    """Supports realized by nonempty convex combinations."""
    unions = {frozenset()}
    for _, u in vertices:
        unions |= {I.union(u) for I in unions}
    return sorted({len(I) for I in unions if I})


def verify_primal(t, r, x, tight):
    require(r > 0, 'nonpositive radius')
    for i, normal in enumerate(M):
        gap = rhs(i, t)+W[i//2]*r-dot(normal, x)
        require((gap == 0) if i in tight else (gap > 0), 'primal active set')


def primal(t, r, active):
    """Average all distinct vertices of the primal optimum at a knot."""
    B = [rhs(i, t)+W[i//2]*r for i in range(len(M))]
    rows = [list(m)+[b] for m, b in zip(M, B, strict=True)]
    eq = [rows[i] for i in sorted(active)]
    _, p = reduce_rows(eq, 6)
    vertices = set()
    for I in combinations(sorted(set(range(len(M)))-active), 6-len(p)):
        A, pivots = reduce_rows(eq+[rows[i] for i in I], 6)
        if len(pivots) < 6:
            continue
        x = tuple(v[-1] for v in A[:6])
        if all(dot(m, x) <= b for m, b in zip(M, B, strict=True)):
            vertices.add(x)
    require(vertices, 'no primal vertex')
    x = tuple(sum(v)/len(vertices) for v in zip(*vertices))
    verify_primal(t, r, x, active)
    return x


def face(active, vertices):
    """Certify the complete simplex on active rows by rank and separating rows."""
    I = sorted(active)
    _, p = reduce_rows([M[i]+(W[i//2],) for i in I], 7)
    dim = len(I) - len(p)
    require(dim == len(vertices)-1, 'wrong dimension')
    distinguish = []
    for j, (_, u) in enumerate(vertices):
        require(set(u) <= active, 'charge on a slack row')
        unique = set(u).difference(*(v for k, (_, v) in enumerate(vertices) if k != j))
        require(unique, 'missing distinguishing row')
        distinguish.append(min(unique))
    sizes = support_sizes(vertices)
    return dict(active=I, rank=len(p), dimension=dim,
                minimum_support=sizes[0],
                shortest_count=sum(len(u) == sizes[0] for _, u in vertices),
                distinguishing_rows=distinguish, support_sizes=sizes)


def vertex(s, u):
    return dict(slope=str(s[0]), intercept=str(s[1]),
                rows=list(u), weights=list(map(str, u.values())))


def ray(t, r, x, sign, m):
    """Check every slack's directional derivative on an exterior ray."""
    require(sign*m >= 0, 'radius decreases on ray')
    tight = set()
    for i, normal in enumerate(M):
        gap = rhs(i, t)+W[i//2]*r-dot(normal, x)
        growth = rhs(i, t+sign)-rhs(i, t)+W[i//2]*m*sign
        require(gap >= 0 and growth >= 0, 'negative ray slack or growth')
        if gap == growth == 0:
            tight.add(i)
    return tight


def negative_tests(t, r, x, active, vertices):
    s, u = vertices[0]
    row = min(u)
    other = next(i for i in u if W[i//2] == 0)
    tests = [
        ('normalization', lambda: verify_dual({i: 2*y for i, y in u.items()}, s)),
        ('dual sign', lambda: verify_dual({**u, row: -u[row]}, s)),
        ('cancellation', lambda: verify_dual({**u, other: u[other]+1}, s)),
        ('score', lambda: verify_dual(u, (s[0]+1, s[1]))),
        ('primal active set', lambda: verify_primal(t, r+1, x, active)),
        ('wrong dimension', lambda: face(active, vertices[:1]+vertices[-1:])),
        ('missing distinguishing row', lambda: face(active, vertices[:-1]+vertices[:1])),
    ]
    for reason, test in tests:
        try:
            test()
        except ValueError as e:
            require(str(e) == reason, 'unexpected rejection')
        else:
            raise ValueError('accepted corrupted data')
    return [name for name, _ in tests]


def profile():
    scores = candidates()
    pieces, cuts = hull(scores)
    require(len(pieces) == len(cuts)+1 and len(cuts) >= 1, 'empty profile')
    require(all(a<b for a, b in zip(cuts, cuts[1:])), 'knot order')
    knots, cells, anchors = [], [], []
    exceptional = []
    for i, t in enumerate(cuts):
        r, v = at(t, scores)
        require(pieces[i] == v[0][0] and pieces[i+1] == v[-1][0], 'adjacent lines')
        I = set().union(*(set(u) for _, u in v))
        x = primal(t, r, I)
        anchors.append((t, r, x, I))
        knots.append(dict(t=str(t), radius=str(r), primal=list(map(str, x)),
                          vertices=[vertex(s, u) for s, u in v], **face(I, v)))
        if len(v)>2:
            exceptional.append((t, r, x, I, v))
    for i, s in enumerate(pieces):
        if i == 0:
            t, r, x, _ = anchors[0]
            I = ray(t, r, x, -1, s[0])
        elif i == len(cuts):
            t, r, x, _ = anchors[-1]
            I = ray(t, r, x, 1, s[0])
        else:
            I = anchors[i-1][3] & anchors[i][3]
        for t, r, _, _ in anchors[max(0, i-1):i+1]:
            require(s[0]*t+s[1] == r, 'endpoint mismatch')
        v = [(s, u) for u in scores[s]]
        require(len(v) == 1, 'nonunique interior optimum')
        cells.append(dict(left=str(cuts[i-1]) if i else None,
                          right=str(cuts[i]) if i<len(cuts) else None,
                          vertex=vertex(*v[0]), **face(I, v)))
    require(len(exceptional) == 1 and len(exceptional[0][-1]) == 4, 'unexpected face')
    return dict(orientations=sum(map(len, scores.values())), distinct_scores=len(scores),
                knots=knots, open_cells=cells, rejected=negative_tests(*exceptional[0]))


if __name__ == '__main__':
    print(json.dumps(profile(), indent=2))
