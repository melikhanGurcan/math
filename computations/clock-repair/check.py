"""Least weighted expansion of closed windows. All inputs are exact."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import json
from random import Random


def need(test):
    if not test:
        raise ValueError("invalid data or certificate")


def data(rows, left, right):
    need(type(rows) in (list, tuple))
    need(all(type(row) in (list, tuple) and len(row) == 4 for row in rows))
    need(all(type(x) in (int, Q) for x in (left, right)) and left <= right)
    for a, b, s, w in rows:
        need(all(type(x) in (int, Q) for x in (a, b, s, w)) and w >= 0)


def line(rows, left, right, key):
    # The reader computes only the single claimed comparison.
    need(type(key) is tuple and len(key) in (1, 3, 4))
    kind, *idx = key
    need(type(kind) is str)
    need(all(type(i) is int and 0 <= i < len(rows) for i in idx))
    if kind == 'zero':
        need(not idx)
        return 0, 1
    need(len(idx) in (2, 3))
    a, b, s, w = rows[idx[0]]
    c, d, t, v = rows[idx[1]]
    if kind == 'edge':
        need(len(idx) == 2)
        return a-d+(s-t)*(right if s < t else left), w+v
    need(len(idx) == 3)
    e, f, u, z = rows[idx[2]]
    need(s < t < u and kind in ('upper', 'lower'))
    den = (u-t)*w+(u-s)*v+(t-s)*z
    if kind == 'upper':
        return (u-s)*c-(u-t)*b-(t-s)*f, den
    return (u-t)*a+(t-s)*e-(u-s)*d, den


def verify(rows, left, right, cert):
    data(rows, left, right)
    need(type(cert) is tuple and len(cert) == 4)
    r, x, y, key = cert
    d, t = line(rows, left, right, key)
    if r is None:
        need(x is None and y is None and d > 0 and t == 0)
    else:
        need(all(type(c) in (int, Q) for c in (r, x, y)))
        need(t > 0 and d == t*r and r >= 0 and left <= x <= right)
        for a, b, s, w in rows:
            need(a+s*x-w*r <= y <= b+s*x+w*r)


def keys(rows):
    yield ('zero',)
    for i, j in product(range(len(rows)), repeat=2):
        yield 'edge', i, j
    ordered = sorted(range(len(rows)), key=lambda i: rows[i][2])
    for i, j, k in combinations(ordered, 3):
        if rows[i][2] < rows[j][2] < rows[k][2]:
            yield 'upper', i, j, k
            yield 'lower', i, j, k


def solve(rows, left, right):
    data(rows, left, right)
    r, witness = Q(0), ('zero',)
    for key in keys(rows):
        d, t = line(rows, left, right, key)
        if d > t*r:
            if not t:
                return None, None, None, key
            r, witness = Q(d, t), key
    x = max([Q(left)]+[Q(a-b-(w+v)*r, t-s) for a, _, s, w in rows
                       for _, b, t, v in rows if s < t])
    y = max((a+s*x-w*r for a, _, s, w in rows), default=Q(0))
    return r, x, y, witness


def eliminate(rows, left, right):
    # Independent elimination. Combine every lower clock bound with
    # every upper clock bound. Never order triples or call the reader.
    data(rows, left, right)
    pos = [(1, -right, 0)]
    neg = [(-1, left, 0)]
    flat = [(0, 1)]
    for a, _, s, w in rows:
        for _, b, t, v in rows:
            if s == t:
                flat.append((a-b, w+v))
            else:
                (pos if s > t else neg).append((s-t, a-b, w+v))
    for p, e, u in pos:
        for n, f, v in neg:
            flat.append((p*f-n*e, p*v-n*u))
    if any(t == 0 and d > 0 for d, t in flat):
        return None
    return max(Q(d, t) for d, t in flat if t)


def deletion(rows, left, right, budget):
    """Return an optimum and a set of omitted indices, or None."""
    data(rows, left, right)
    need(type(budget) is int and budget >= 0)
    def visit(kept, remaining):
        current = tuple(rows[i] for i in kept)
        cert = solve(current, left, right)
        verify(current, left, right, cert)
        r, _, _, key = cert
        best = None if r is None else (r, sorted(set(range(len(rows)))-set(kept)))
        if remaining == 0 or r == 0:
            return best
        for j in sorted(set(key[1:])):
            q = visit(kept[:j]+kept[j+1:], remaining-1)
            if q is not None and (best is None or q[0] < best[0]):
                best = q
        return best
    return visit(tuple(range(len(rows))), budget)


def drop_tests(full):
    rng = Random(7159)
    tests = fixed = improved = 0
    for _ in range(256 if full else 16):
        n = rng.randrange(3, 8)
        rows = [(rng.randrange(-6, 1), rng.randrange(1, 6),
                 rng.randrange(-4, 5), rng.randrange(3)) for _ in range(n)]
        rows = [(a+i, b+i, s, w) for i, (a, b, s, w) in enumerate(rows)]
        initial = eliminate(rows, -1, 2)
        for k in (1, 2):
            options = [eliminate([rows[i] for i in kept], -1, 2)
                       for kept in combinations(range(n), n-k)]
            ref = min((x for x in options if x is not None), default=None)
            found = deletion(rows, -1, 2, k)
            need((found is None) == (ref is None))
            if found is not None:
                val, omitted = found
                need(len(omitted) <= k and val == ref)
                need(val == eliminate([x for i, x in enumerate(rows) if i not in omitted], -1, 2))
                fixed += initial is None
                improved += initial is not None and val < initial
            tests += 1
    return dict(queries=tests, infeasible_to_feasible=fixed, strictly_smaller=improved)


def run(full):
    examples = []
    for name, rows, left, right in [
        ('empty', [], -1, 1),
        ('equal slopes', [(0, 0, 1, 1), (3, 4, 1, 1)], -1, 1),
        ('endpoint', [(0, 0, 0, 0), (2, 2, 1, 1)], -1, 1),
        ('uniform', [(-1, 1, 0, 1), (2, 4, 1, 1), (-1, 1, 2, 1)], -4, 4),
        ('middle moves', [(-1, 1, 0, 0), (2, 4, 1, 1), (-1, 1, 2, 0)], -4, 4),
        ('fixed triple', [(-1, 1, 0, 0), (2, 4, 1, 0), (-1, 1, 2, 0)], -4, 4),
        ('inverted', [(3, -1, 0, 2)], 0, 0),
        ('fractions', [(0, 1, Q(1,3), Q(1,2)), (3, 4, Q(2,3), 0)], -1, 1),
    ]:
        cert = solve(rows, left, right)
        verify(rows, left, right, cert)
        need(cert[0] == eliminate(rows, left, right))
        examples.append([name, *[None if x is None else str(x) for x in cert[:3]], list(cert[3])])
    counts = {'zero': 0, 'edge': 0, 'triple': 0, 'fixed': 0}
    def compare(rows, left, right):
        cert = solve(rows, left, right)
        need(cert[0] == eliminate(rows, left, right))
        verify(rows, left, right, cert)
        kind = cert[3][0]
        counts['fixed' if cert[0] is None else
               ('triple' if kind in ('upper','lower') else kind)] += 1
    bank = [(c-h,c+h,s,w) for c,s,h,w in product((-2,2),(-1,0,1),(0,1),(0,1))]
    for n in range(4):
        for rows in combinations_with_replacement(bank, n):
            for left, right in ((-2, 2), (1, 1)):
                compare(rows, left, right)
    grid = sum(counts.values())
    rng = Random(23687)
    more = 4096 if full else 128
    for _ in range(more):
        n = rng.randrange(2, 10)
        rows = [(rng.randrange(-9, 7), rng.randrange(-6, 10),
                 rng.randrange(-5, 6),rng.randrange(4)) for _ in range(n)]
        compare(rows, rng.randrange(-4, 1), rng.randrange(5))
    bad = 0
    rows = [(-1,1,0,1),(2,4,1,1),(-1,1,2,1)]
    r, x, y, k = solve(rows,-4,4)
    for trial in ((0,x,y,k),(r,5,y,k),(r,x,y-1,k),(r,x,y,('zero',)),
                  (r,x,y,('upper',2,1,0)),(None,None,None,k),
                  (r,x,y,('edge',1,7)),(r,x,y,('lower',0,1,2))):
        try:
            verify(rows,-4,4,trial)
        except ValueError:
            bad += 1
    need(bad == 8 and sum(counts.values()) == grid+more)
    for attempt in (lambda: verify(iter(rows), -4, 4, (0, 0, 0, ('zero',))),
                    lambda: solve([iter(rows[0])], -4, 4),
                    lambda: deletion(rows, -4, 4, -1),
                    lambda: deletion(rows, -4, 4, False),
                    lambda: deletion(rows, -4, 4, Q(1, 2))):
        try:
            attempt()
        except ValueError:
            continue
        raise ValueError("accepted invalid input")
    return dict(grid=grid, seeded=more, cases=counts, rejected=bad, deletion=drop_tests(full), examples=examples)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--full', action='store_true')
    print(json.dumps(run(cli.parse_args().full), indent=2))
