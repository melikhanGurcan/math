"""Signed interval reader. Only the odd-cut reader and standard library are imported."""
from itertools import combinations

from dual import fields, require, verify


def checked_signed(n, edges, proof):
    """Translate by an independent strictly positive offset."""
    edges = list(edges)
    require(all(type(c) is int for _, _, c in edges), 'integer price')
    shift = 1+sum(abs(c) for _, _, c in edges)
    if type(proof) is list and len(proof) == 3:
        y = fields(proof[1], n)
        require(all(type(v) is int for v in y), 'potentials')
        proof = [proof[0], [v+shift for v in y], proof[2]]
    price = verify(n, [(i, j, c+shift) for i, j, c in edges], proof)
    return None if price is None else price-(n//2)*shift


def check(n, e, h, z, t, d, s, weights, proof):
    """Check a signed optimum and return the weight of the free edges."""
    require(all(type(x) is int and x >= 0 for x in (n, e, h, z, t, d, s)), 'input type')
    require(2 <= t <= n and z.bit_length() <= n*(n-1)//2, 'size')
    require(type(weights) is tuple and len(weights) == n*(n-1)//2
            and all(type(x) is int for x in weights), 'weights')
    l, u, source, seed, branches, top, cuts = fields(proof, 7)
    require(all(type(x) is int and x >= 0 for x in (l, u))
            and not (e & ~l or l & ~h or h & ~u or u & ~z), 'masks')
    require(all(type(x) is list for x in (seed, branches, cuts)), 'records')
    pair = {1 << i: edge for i, edge in enumerate(combinations(range(n), 2))}
    bit = {edge: f for f, edge in pair.items()}
    val = dict(zip(pair, weights, strict=True))
    known = [f for f in pair if f & h]
    pins = e | sum(f for f in known if val[f] < 0)
    require(not pins & ~l and all(val[f] > 0 for f in pair if f & (u ^ h)), 'signs')

    def used(g):
        return {v for f in pair if g & f for v in pair[f]}

    def cost(g):
        return sum(val[f] for f in pair if g & f)

    def span(g, record):
        edges, sep, parts = fields(record, 3)
        require(type(edges) is list and type(sep) is int and type(parts) is list, 'rank')
        covered = set()
        for row in edges:
            i, j = fields(row, 2)
            require(type(i) is type(j) is int and bool(bit.get((i, j), 0) & g), 'pair')
            covered.update(row)
        require(len(covered) == 2*len(edges), 'intersection')
        if len(covered) == n:
            require(sep == 0 and not parts, 'unused barrier')
        else:
            prices = [(*ij, 0) for f, ij in pair.items() if f & g]
            require(verify(n, prices, [sep, parts]) is None, 'barrier')
            require(len(covered)+len(parts) == n+sep.bit_count(), 'rank equality')
        a = max((t+d+1)//2, t+d-len(edges))
        b = min(s, g.bit_count()+d)
        return (a, b) if len(used(g)) >= t and a <= b else None

    ref = span(h, source)
    require(span(u, top) == ref, 'upper span')
    if ref is None or ref[1] < s:
        require(l == (pins if ref is None else h) and not seed and not branches, 'special')
    else:
        r = t+d-ref[0]
        k = max(0, t-2*r)
        require(len(seed) == r and all(type(f) is int and f in pair and l & f for f in seed)
                and len({v for f in seed for v in pair[f]}) == 2*r, 'lower seed')
        require(len(used(l)) >= t and l.bit_count()+d >= s, 'lower quotas')
        q = max(0, s-d)
        if pins.bit_count() >= q:
            q = 0
        priority = {f: 0 if f & pins else val[f] for f in known}
        pool = sorted(known, key=lambda f: (priority[f], f))[:q]
        size = max(0, q-r-k)
        choices = combinations(pool, size)
        prices = []
        for expected, record in zip(choices, branches, strict=True):
            extra, data = fields(record, 2)
            require(type(extra) is int and extra == sum(expected), 'filler')
            rest = [f for f in known if not f & extra]
            labels = sorted({v for f in rest for v in pair[f]})
            m = len(labels)
            if m < 2*r+k:
                require(data is None, 'short branch')
                continue
            index = {v: i for i, v in enumerate(labels)}
            graph = [(index[pair[f][0]], index[pair[f][1]], priority[f]) for f in rest]
            for vertex in labels:
                offer = min(priority[f] for f in rest if vertex in pair[f])
                for j in range(m, 2*(m-r)):
                    graph.append((index[vertex], j, offer if j < m+k else 0))
            optimum = verify(2*(m-r), graph, data)
            if optimum is not None:
                prices.append(optimum+cost(extra & ~pins))
        require(bool(prices) and min(prices) == cost(l & ~pins), 'lower price')

    # Generate the minimal overweight sets by increasing index tuples.
    # The reader allows the submitted records in any order.
    records = {}
    for item in cuts:
        g, row = fields(item, 2)
        require(type(g) is int and g not in records, 'duplicate cut')
        records[g] = row
    choices = sorted((f for f in pair if f & (z ^ h) and val[f] > 0),
                     key=lambda f: (-val[f], f))
    suffix = [0]*(len(choices)+1)
    for i in reversed(range(len(choices))):
        suffix[i] = suffix[i+1]+val[choices[i]]
    stack = [(h, 0, cost(u ^ h))]
    while stack:
        g, start, slack = stack.pop()
        for i in range(start, len(choices)):
            if suffix[i] <= slack:
                break
            f = choices[i]
            if val[f] > slack:
                require((g | f) in records and span(g | f, records.pop(g | f)) != ref,
                        'overweight omission or feasible extension')
            else:
                stack.append((g | f, i+1, slack-val[f]))
    require(not records, 'unused cuts')
    return cost(u ^ l)


def check_range(n, e, h, z, b, p, q, low, high, weights, proof):
    require(all(type(x) is int and x >= 0 for x in (n, e, h, z, b, p, q, low, high)),
            'input')
    require(z.bit_length() <= n*(n-1)//2 and low <= high and p <= q
            and 2 <= b-q <= b-p <= n, 'bounds')
    allowed, d, inner = fields(proof, 3)
    require(type(d) is int and p <= d <= q, 'budget')
    score = check(n, e, h, allowed, b-d, d, high, weights, inner)
    pairs = list(combinations(range(n), 2))
    used = {v for i, edge in enumerate(pairs) if h >> i & 1 for v in edge}
    first = max(p, b-len(used))
    if 2*high < b or high+len(inner[2][0]) < b or first > q:
        require((allowed, d) == (z, q), 'empty')
    elif first == p:
        require((allowed, d) == (z, p), 'whole mask')
    else:
        narrow = sum(1 << i for i, (x, y) in enumerate(pairs)
                     if z >> i & 1 and x in used and y in used)
        require((allowed, d) == (narrow, first), 'restricted mask')
    return score
