"""Independent reader for a widest interval preserving all contributed counts.

No optimizer imports. The reader uses the odd-cut and prefix proof checkers.
"""
from itertools import combinations
from types import SimpleNamespace

from dual import verify, require, fields
from reader import Reader


def check(n, e, h, z, t, d, s, certificate):
    """Return the exact width, rejecting invalid proofs or instances."""
    require(all(type(x) is int and x >= 0 for x in (n, e, h, z, t, d, s)), 'input type')
    require(2 <= t <= n and z.bit_length() <= n*(n-1)//2, 'ranges')
    l, u, old, payment, new, table = fields(certificate, 6)
    require(type(l) is int and type(u) is int and min(l, u) >= 0, 'endpoints')
    require(not (e & ~l or l & ~h or h & ~u or u & ~z), 'nested masks')
    require(type(table) is list, 'table type')
    bit = {(a, b): 1 << k for k, (a, b) in enumerate(combinations(range(n), 2))}

    def labels(g):
        return {v for p in bit if bit[p] & g for v in p}

    def rank(g, proof):
        matching, cut, parts = fields(proof, 3)
        require(type(matching) is list and type(cut) is int and type(parts) is list,
                'rank proof')
        vertices = set()
        for edge in matching:
            a, b = fields(edge, 2)
            require(type(a) is int and type(b) is int and bit.get((a, b), 0) & g,
                    'matching edge')
            vertices.update(edge)
        require(len(vertices) == 2*len(matching), 'matching overlap')
        if len(vertices) == n:
            require(cut == 0 and not parts, 'unused separator')
        else:
            edges = [(a, b, 0) for (a, b), v in bit.items() if v & g]
            require(verify(n, edges, [cut, parts]) is None, 'odd sets')
            require(len(vertices)+len(parts) == n+cut.bit_count(), 'rank equality')
        return len(matching)

    b = t+d
    floor = (b+1)//2

    def endpoints(g, k):
        left, right = max(floor, b-k), min(s, g.bit_count()+d)
        if len(labels(g)) >= t and left <= right:
            return left, right
        return None

    k = rank(h, old)
    if u == h:
        require(new is None, 'unneeded rank proof')
        top = k
    else:
        top = rank(u, new)
    contribution = endpoints(h, k)
    require(contribution == endpoints(u, top), 'upper contribution')
    if contribution is None:
        require(l == e and payment is None, 'empty contribution')
        j = b-s-1
    else:
        a, high = contribution
        if high < s:
            require(l == h == u and payment is None and not table, 'rigidity')
            return 0
        # Rebuild the binary cost graph without using the construction code.
        r = b-a
        n2 = 2*(n-r)
        installed = labels(e)
        prices = [(v, w, int(not (f & e))) for (v, w), f in bit.items() if f & h]
        for v in range(n):
            for w in range(n, n2):
                prices.append((v, w, int(v not in installed and w >= 2*n-t)))
        cost = verify(n2, prices, payment)
        require(cost is not None, 'matching completion')
        support = [bit[i, j] for i, j in payment[0] if j < n]
        require(len(support) == r and all(f & l for f in support), 'lower matching')
        require(len(labels(l)) >= t and l.bit_count() == max(s-d, e.bit_count()+cost),
                'lower size')
        j = b-a
    if u != z:
        require(s >= floor, 'unreachable floor')
        m = u.bit_count()+1
        reader = Reader(SimpleNamespace(n=n, installed=h, allowed=z))
        if contribution is None:
            if (t-1)*(t-2)//2 >= m:
                for group in combinations(range(n), t-1):
                    mask = reader.inside(sum(1 << v for v in group))
                    require(h & ~mask or mask.bit_count() < m, 'larger thin graph')
        else:
            require(contribution[0] > floor, 'open upper endpoint')
        if j >= k:
            reader.exclude(j, m, table)
        else:
            require(not table, 'unused records')
    else:
        require(not table, 'full mask')
    return u.bit_count()-l.bit_count()


def check_range(n, e, h, z, b, p, q, low, high, certificate):
    """Verify the chosen mask and budget and then the resulting widest interval."""
    require(all(type(v) is int and v >= 0 for v in (n, e, h, z, b, p, q, low, high)),
            'range data')
    require(p <= q and low <= high and 2 <= b-q <= b-p <= n, 'bounds')
    allowed, drop, proof = fields(certificate, 3)
    require(type(drop) is int and p <= drop <= q, 'chosen budget')
    require(z.bit_length() <= n*(n-1)//2, 'original mask')
    width = check(n, e, h, allowed, b-drop, drop, high, proof)
    # The original graph and its matching have been verified by check().
    k = len(proof[2][0])
    pairs = list(combinations(range(n), 2))
    used = {v for i, pair in enumerate(pairs) if h >> i & 1 for v in pair}
    first = next((d for d in (max(p, b-len(used)),)
                  if d <= q and b <= 2*high and b <= high+k), None)
    if first is None:
        require(drop == q and allowed == z, 'empty range')
    elif first == p:
        require(drop == p and allowed == z, 'full range')
    else:
        mask = sum(1 << i for i, (v, w) in enumerate(pairs)
                   if z >> i & 1 and v in used and w in used)
        require(drop == first and allowed == mask, 'incident restriction')
    return width
