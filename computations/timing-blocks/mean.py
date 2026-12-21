"""Exact synthetic checks for certificates with affine total means."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import json


def check(flag):
    if not flag:
        raise ArithmeticError("certificate mismatch")


def residual(row, target):
    n, m, v, w = row
    return m*v - n*w - target*n*m


def valid(rows, target):
    """Check unnormalized row segments, without invoking a centre."""
    for first, last in combinations_with_replacement(rows, 2):
        c = residual(first, target)
        z = residual(last, target)
        a = residual([y-x for x, y in zip(first, last)], target)
        b = z-a-c
        if min(c, z) < 0 or (a > 0 and -2*a < b < 0 and b*b > 4*a*c):
            return False
    return True


def normalize(rows, target, g, beta):
    ans = []
    for row in rows:
        n, m, v, w = row
        check(min(n, m) > 0)
        total = n+m
        p = Q(n, total)
        check(v+w == g*total + beta*n)
        e = Q(residual(row, target), total**2)
        check(e == Q(v, total)-(g+target)*p+(target-beta)*p*p)
        ans.append((p, e))
    return ans


def common(data, k):
    """Even with a singleton intersection, no root isolation is needed."""
    def point(x, e, y, f):
        if x <= y:
            return x
        width = k*(x-y)**2
        if width <= e:
            return y
        if width <= f:
            return x
        return (f-e+k*(x*x-y*y))/(2*k*(x-y))
    return max(min(point(x, e, y, f) for y, f in data) for x, e in data)


def hull(points):
    """Indices are abscissae. Remove points on straight segments."""
    d = {}
    for x, y in points:
        d[x] = min(d.get(x, y), y)
    out = []
    for x in sorted(d):
        while len(out) >= 2:
            a, b = out[-2:]
            if (b-a)*(d[x]-d[a]) > (x-a)*(d[b]-d[a]):
                break
            out.pop()
        out.append(x)
    return out


def triples(marks):
    if len(marks) == 1:
        yield (marks[0],)*3
    for i in range(1, len(marks), 2):
        yield marks[i-1], marks[i], marks[min(i+1, len(marks)-1)]


def ratio(x):
    return x/(1-x)


def pieces(rows, target, g, beta):
    data = normalize(rows, target, g, beta)
    if any(e < 0 for _, e in data):
        return []
    k = target-beta
    lo = min(p for p, _ in data)
    hi = max(p for p, _ in data)
    if k == 0 or lo == hi:
        return [(ratio(lo), ratio(hi), g-k*lo, Q(0))]
    if k < 0:
        marks = hull((p, e-k*p*p) for p, e in data)
        return [(ratio(l), ratio(r), g-k*a, Q(0)) for l, a, r in triples(marks)]
    a = common(data, k)
    if any(e < k*(p-a)**2 for p, e in data):
        return []
    check(lo <= a <= hi)
    cuts = sorted({ratio(lo), ratio(a), ratio(hi)})
    return [(l, r, g-k*a*(2-a), k*(1-a)**2) for l, r in zip(cuts, cuts[1:])]


def bern(rows, target, cert):
    """Recover the middle coefficient from three original row costs."""
    ratios = [Q(n, m) for n, m, _, _ in rows]
    end = min(ratios)
    for l, r, a, b in cert:
        if l != end or r < l:
            return False
        for n, m, v, w in rows:
            def cost(t):
                return v-target*n-t*w+(a+b*t)*(t*m-n)
            x, y = cost(l), cost(r)
            mid = 2*cost((l+r)/2)-(x+y)/2
            if min(x, mid, y) < 0:
                return False
        end = r
    return end == max(ratios) and bool(cert)


def grid():
    # Enumerate nondecreasing triples with repetition. Counts differ by row.
    ctr = Counter()
    for ps in combinations_with_replacement([Q(i, 4) for i in range(1, 4)], 3):
        for es in product([Q(j, 64) for j in (-1, 0, 1, 4, 9)], repeat=3):
            for k in (-1, 0, 1):
                for beta, g in [(Q(0), Q(0)), (Q(-1), Q(1, 3)), (Q(1), Q(-1, 3))]:
                    target = k+beta
                    rows = []
                    for size, p, slack in zip((192, 384, 576), ps, es):
                        mu = g+beta*p
                        v = p*mu+target*p*(1-p)+slack
                        row = tuple(size*z for z in (p, 1-p, v, mu-v))
                        check(all(t.denominator == 1 for t in row))
                        rows.append(tuple(map(int, row)))
                    cert = pieces(rows, target, g, beta)
                    ok = valid(rows, target)
                    check(bool(cert) == ok)
                    ctr["cases"] += 1
                    if not ok:
                        ctr["infeasible"] += 1
                        if min(es) >= 0:
                            ctr["interior violations only"] += 1
                        continue
                    check(bern(rows, target, cert))
                    bound = 1 if k <= 0 or len(set(ps)) == 1 else 2
                    check(len(cert) <= bound)
                    ctr[f"{len(cert)} piece"] += 1
                    if len(set(ps)) < 3:
                        ctr["valid repeated share"] += 1
    return dict(ctr)


def prefix_rows(scores):
    total = sum(scores)
    s = 0
    for n, z in enumerate(scores[:-1], start=1):
        s += z
        yield n, len(scores)-n, s, total-s


def signs(K):
    # All prefix rows. Use integers after clearing denominators.
    d = K+1
    scores = []
    for i in range(1, d+1):
        scores.extend([1]*(2*i-1)+[-1]*(2*d-2*i+1))
    N = len(scores)
    check(N == 2*d*d and sum(scores) == 0)
    rows = list(prefix_rows(scores))
    tight = [n for n, m, v, w in rows if m*v-n*w+n*m == 0]
    check(tight == [2*i*d for i in range(1, d)])
    check(all(residual(row, -1) >= 0 for row in rows))
    all_marks = hull((n, v) for n, _, v, _ in rows)
    check(all_marks == [1]+tight+[N-1])
    checks = 0
    for marks, panel in ((tight, [rows[i-1] for i in tight]), (all_marks, rows)):
        cover = list(triples(marks))
        check(len(cover) == max(1, len(marks)//2))
        for left, pivot, right in cover:
            for s in (left, right):
                for n, m, v, w in panel:
                    # Multiply the affine cost at s/(N-s) by N*(N-s).
                    f = N*((v+n)*(N-s)-s*w) + pivot*(s*m-n*(N-s))
                    check(f == N*(2*N*((n+v)//2)-n*n+(s-n)*(pivot-n)))
                    check(f >= 0)
                    checks += 1
    return len(rows), checks


def examples():
    # A singleton intersection at a = 1/2. Merging the two pieces fails.
    scores = [1]*5 + [-1] + [1, -1]*2 + [1] + [-1]*5
    full = list(prefix_rows(scores))
    rows = [full[5], full[9]]
    check(rows == [(6, 10, 4, -4), (10, 6, 4, -4)])
    cert = pieces(rows, 1, Q(0), Q(0))
    check(len(cert) == 2 and cert[0][1] == 1 and bern(rows, 1, cert))
    check(not bern(rows, 1, [(cert[0][0], cert[1][1], *cert[0][2:])]))
    # Adding unmarked prefixes keeps all single rows valid but breaks the hull.
    check(all(residual(row, 1) >= 0 for row in full))
    check(not valid([full[0], full[-1]], 1))
    check(not pieces(full, 1, Q(0), Q(0)))
    for K in range(2, 17):
        m = K-1
        full = list(prefix_rows([1]*m + [1, -1]*m + [-1]*m))
        rows = [full[m+2*i-1] for i in range(K)]
        cert = pieces(rows, 1, Q(0), Q(0))
        check(len(cert) == 2 and bern(rows, 1, cert))
    # Equal class means p yield mu=p, tau=0 and effective target -1.
    for K in range(1, 17):
        d = K+1
        rows = [(i*d, (d-i)*d, i*i, i*(d-i)) for i in range(1, d)]
        cert = pieces(rows, 0, Q(0), Q(1))
        check(len(cert) == max(1, K//2) and bern(rows, 0, cert))
    # A nonconstant total mean with tau=0 and effective target +1.
    rows = [(6, 10, 4, 6), (10, 6, 4, 2)]
    cert = pieces(rows, 0, Q(1), Q(-1))
    check(len(cert) == 2 and bern(rows, 0, cert))
    # An interior touch does not by itself guarantee a single piece.
    rows = [(n, 72-n, v, -v) for n, v in zip(range(12, 61, 12), (0, -15, -18, -15, 0))]
    check(valid(rows, -1))
    cert = pieces(rows, -1, Q(0), Q(0))
    check(len(cert) == 2 and bern(rows, -1, cert))
    check(not bern(rows, -1, [(Q(1, 5), Q(5), Q(1, 2), Q(0))]))


def main():
    examples()
    counts = [signs(K) for K in range(1, 33)]
    print(json.dumps({"triple grid": grid(), "signed prefix families": len(counts),
                      "proper prefixes": sum(n for n, _ in counts),
                      "endpoint tests across both panels": sum(m for _, m in counts),
                      "positive selected families": 15, "nonconstant families": 17,
                      "negative checks": ["merged cut", "new prefix pair", "one interior touch"]},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
