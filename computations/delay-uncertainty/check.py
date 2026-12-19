"""Exact box and shift results for a synthetic delay model. Python 3.11+."""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


source = Path(__file__).resolve().parents[1] / "full-delay-axis" / "profile.py"
names = ("N", "D", "H", "W", "J")
data = {a.targets[0].id: ast.literal_eval(a.value)
        for a in ast.parse(source.read_text(encoding="utf-8")).body
        if isinstance(a, ast.Assign) and isinstance(a.targets[0], ast.Name)
        and a.targets[0].id in names}
N, D, H, W, J = (data[k] for k in names)
check(len(N) == len(D) == len(H) == len(W) == 13 and J == 9, "model")
M = tuple(tuple(s*x for x in row) for row in N for s in (-1, 1))
HELD = (0, 2, 5)
P = (6, 23, 16, 24, 19)
LO, HI = Q(7, 60), Q(7, 6)
A, B, C = (6, 23, 24), (6, 18, 24), (6, 17, 18, 24)
FULL = (16, 19, 23, 24)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def base(r):
    h = (r-LO)/(HI-LO)
    s, y = (-52+77*h)/15, (293-763*h)/60
    return (Q(1, 3)-5*r-s, y, -Q(7, 3)-r-2*s, -5, 2*r-Q(4, 3), s)


def slack(r, x, increment=0):
    t = 10*r-5
    return tuple(H[i//2] + (-1)**(i+1)*(D[i//2] - (t if i//2 == J else 0))
                 + (r+increment)*W[i//2] - dot(row, x) for i, row in enumerate(M))


def reduce_rows(matrix, width):
    """Gauss-Jordan elimination, with the last column reserved."""
    a = [list(map(Q, row)) for row in matrix]
    for j in range(width):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [x/a[j][j] for x in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [x-row[j]*y for x, y in zip(row, a[j], strict=True)]
    if any(row[-1] for row in a[width:]):
        return None
    return tuple(-row[-1] for row in a[:width])


def circuits(active):
    """Minimal cancellations, retaining the signed residual on the three box axes."""
    out = {}
    for mask in product((0, 1), repeat=3):
        cols = (1, 3, 4) + tuple(j for j, flag in zip(HELD, mask) if flag)
        for size in range(1, len(cols)+2):
            for rows in combinations(sorted(active), size):
                v = reduce_rows([[M[i][j] for i in rows] for j in cols], size-1)
                if v is None or any(x <= 0 for x in v):
                    continue
                v += (Q(1),)
                mass = dot(v, [W[i//2] for i in rows])
                if mass == 0:
                    check(rows == (0,), "unexpected zero radius mass")
                    continue
                v = tuple(x/mass for x in v)
                residual = tuple(dot(v, [M[i][j] for i in rows]) for j in range(6))
                check(all(residual[j] == 0 for j in cols), "bad cancellation")
                out[rows, tuple(residual[j] for j in HELD)] = v
    return out


def allowed(res, pattern):
    # F = both sides active, I = neither, L = lower only, U = upper only.
    return all(x == 0 or s == "F" or s == ("L" if x > 0 else "U")
               for x, s in zip(res, pattern, strict=True))


def minima(candidates, pattern):
    pairs = [(len(rows), len(rows)+sum(x != 0 for x in res), rows)
             for rows, res in candidates if allowed(res, pattern)]
    m, n = min(x[0] for x in pairs), min(x[1] for x in pairs)
    return (m, n, tuple(sorted({rows for a, _, rows in pairs if a == m})),
            tuple(sorted({rows for _, b, rows in pairs if b == n})))


def describe(v):
    return " ".join(map(str, v))


def group_contacts(label, r, extra, expected):
    g = slack(r, base(r))
    active = set(P) | set(extra)
    check(min(g) >= 0 and {i for i, x in enumerate(g) if not x} == active, label)
    rays = circuits(active)
    check(rays[FULL, (0, 0, 0)] == (Q(1, 10),)*4, "unrestricted lower bound")
    groups = {}
    totals = Counter()
    for pattern in product("FILU", repeat=3):
        m, n, by_rows, by_total = minima(rays, pattern)
        totals[m, n] += 1
        groups.setdefault((by_rows, by_total, n), []).append("".join(pattern))
    check(totals == expected, "contact counts")
    check(minima(rays, "III") == (4, 4, (FULL,), (FULL,)), "positive widths")
    if not extra:
        check(len([1 for _, res in rays if not any(res)]) == 1, "full uniqueness")
        check(minima(rays, "FFI")[2] == (A,), "free fifth coordinate")
        check(all(res[2] == res[0]+2*res[1] for _, res in rays), "affine line")
        check(rays[(6, 16, 19), (Q(1, 7), -Q(2, 7), -Q(3, 7))]
              == (Q(1, 7), Q(2, 7), Q(1, 7)), "asymmetric loss")
        check(not allowed((1, -2, -3), "FFI"), "invalid projected transfer")
    return {
        "counts_by_model_and_total_minima": {describe(k): v for k, v in totals.items()},
        "patterns": [{"cases": describe(cases),
                      "fewest_model": [describe(rows) for rows in m],
                      "fewest_total": [describe(rows) for rows in n], "total_size": size}
                     for (m, n, size), cases in groups.items()],
        "rays": [{"rows": describe(rows), "weights": describe(w), "residual": describe(res)}
                 for (rows, res), w in sorted(rays.items())],
    }


def cap(r):
    return 10+base(r)[0]


def increments(r, d, h):
    return (d/Q(3), (3*d-3*h-2*r)/7, (3*d-8*r)/7)


def point(r, d, h):
    p = max(increments(r, d, h))
    z = min(h, 2*r, max(Q(0), 2*(d-3*r)/9))
    u = d-3*p-z
    x = tuple(a+b for a, b in zip(base(r), (-d, -3*u-z, d, 0, u, z), strict=True))
    return p, z, x


def region(r, d, h, piece):
    # h capped at 2r. The third plane wins on the upper face of piece 2.
    k = 3*r+Q(9, 2)*h
    common = (r-LO, HI-r, d, cap(r)-d, h, 2*r-h)
    return common + ((3*r-d,), (d-3*r, k-d), (d-k,))[piece]


def vertices(piece):
    zero = region(Q(0), Q(0), Q(0), piece)
    samples = [region(*(Q(j == k) for j in range(3)), piece) for k in range(3)]
    forms = [[s[i]-b for s in samples]+[b] for i, b in enumerate(zero)]
    out = set()
    for triple in combinations(forms, 3):
        v = reduce_rows(triple, 3)
        if v is not None and min(region(*v, piece)) >= 0:
            out.add(v)
    check(len(out) >= 4, "empty affine region")
    return sorted(out)


def check_regions():
    out = []
    for piece in range(3):
        points = vertices(piece)
        for r, d, h in points:
            p, z, x = point(r, d, h)
            check(z == (0, 2*(d-3*r)/9, h)[piece], "shift branch")
            check(p == increments(r, d, h)[int(piece == 2)], "radius branch")
            g = slack(r, x, p)
            check(min(g) >= 0 and 0 <= z <= h, "primal violation")
            check(tuple(x[j]-base(r)[j] for j in HELD) == (-d, d, z), "box")
            check((g[0], g[6], g[17], g[18], g[23], g[24]) ==
                  (cap(r)-d, 0, 6*r-3*z, 2*r+7*p-3*d+3*z, 9*p-3*d, 0),
                  "contact identities")
            if d > 0:
                check(all(a > 0 for i, a in enumerate(g) if i not in (0, 6, 17, 18, 23, 24)),
                      "unexpected contact")
        out.append([describe(v) for v in points])
    return out


def shifted():
    rays = circuits((0, 6, 17, 18, 23, 24))
    check({rows for rows, _ in rays} == {A, B, C, (17, 18, 24), (17, 23, 24)}
          and len(rays) == 5, "shifted circuits")
    for (rows, res), w in rays.items():
        if rows not in (A, B, C):
            check(17 in rows and res[2] > 0, "unavailable lower side")
            continue
        check(res[0] <= 0 <= res[1] and res[2] <= 0, "wrong box side")
        # Compare affine functions on a basis, independently of which plane wins.
        for r, d, h in [(Q(0), Q(0), Q(0)), (Q(1), Q(0), Q(0)),
                        (Q(0), Q(1), Q(0)), (Q(0), Q(0), Q(1))]:
            g = slack(r, base(r))
            lower = dot(res, (-d, d, h))-dot(w, [g[i] for i in rows])
            check(lower == increments(r, d, h)[(A, B, C).index(rows)], "dual plane")
        check(len(rows)+sum(x != 0 for x in res) == (6 if rows == C else 5), "size")
    examples = []
    for d, h, targets in [(3, Q(1, 3), (A, B)), (6, 1, (A, B, C)),
                          (7, 0, (B,)), (7, 1, (B, C)), (7, 2, (C,))]:
        r, d, h = Q(1, 2), Q(d), Q(h)
        p, z, x = point(r, d, h)
        g = slack(r, x, p)
        check(min(g) >= 0 and cap(r) >= d, "example primal")
        tight = [i for i, s in enumerate(g) if not s]
        for left, right, bottom in product((0, 1), repeat=3):
            pattern = ("U" if left else "F")+("L" if right else "F")
            low, high = (z == -bottom), (z == h)
            pattern += ("F" if low else "U") if high else ("L" if low else "I")
            actual = {rows for rows, res in circuits(tight) if allowed(res, pattern)}
            check(actual == set(targets), "tie example")
        examples.append({"d": str(d), "h": str(h), "radius": str(r+p),
                         "winners": [describe(rows) for rows in targets]})
    check(min(slack(Q(1, 2), point(Q(1, 2), Q(10), Q(0))[2],
                    point(Q(1, 2), Q(10), Q(0))[0])) < 0, "infeasible shift")
    return {"vertices_r_d_capped_h": check_regions(), "examples_at_t_0": examples}


def main():
    out = {
        "left": group_contacts("left", LO, (13, 14, 21), {(2, 3): 32, (3, 4): 14, (4, 4): 18}),
        "interior": group_contacts("interior", Q(1), (), {(3, 4): 24, (4, 4): 40}),
        "right": group_contacts("right", HI, (12, 15, 20), {(2, 3): 32, (3, 4): 20, (4, 4): 12}),
        "shifted": shifted(),
    }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
