"""Signed switch values. A priced matching per lower branch and an upper antichain."""
from itertools import combinations

from blossom import perfect
from box import reduce_query
from dual import require
from stability import units
from windows import Window


def signed_perfect(n, edges):
    """Translate an integer price assignment and return potentials in the original units."""
    edges = list(edges)
    require(all(type(c) is int for _, _, c in edges), 'integer price')
    shift = max([0]+[-c for _, _, c in edges])
    proof = perfect(n, [(i, j, c+shift) for i, j, c in edges])
    if len(proof) == 3:
        proof[1] = [y-shift for y in proof[1]]
    return proof


def lower(window, t, d, s, value):
    """Return a minimum L, an r-matching in L and the list of priced branches."""
    e, h = window.e, window.h
    e |= sum(f for f in units(h) if value[f] < 0)
    r = min((t+d)//2, window.rank)
    if window.used.bit_count() < t or s < t+d-r:
        return e, [], []
    if s > h.bit_count()+d:
        return h, [], []
    k = max(0, t-2*r)
    q = s-d if s-d > e.bit_count() else 0
    price = {f: 0 if f & e else value[f] for f in units(h)}
    pool = sorted(units(h), key=price.get)[:q]
    records = []
    best = None
    for extra in combinations(pool, max(0, q-r-k)):
        filler = sum(extra)
        remaining = h ^ filler
        labels = list(units(window.incident(remaining)))
        m = len(labels)
        if m < 2*r+k:
            records.append([filler, None])
            continue
        index = {v: i for i, v in enumerate(labels)}
        original = {}
        offers = [[] for _ in labels]
        for f in units(remaining):
            i, j = (index[v] for v in units(window.bits[f]))
            original[i, j] = f
            offers[i].append((price[f], f))
            offers[j].append((price[f], f))
        cheapest = list(map(min, offers))
        edges = [(i, j, price[f]) for (i, j), f in original.items()]
        for x, (cost, _) in enumerate(cheapest):
            edges.extend((x, m+i, cost if i < k else 0) for i in range(m-2*r))
        proof = perfect(2*(m-r), edges)
        records.append([filler, proof])
        if len(proof) == 2:
            continue
        seed = [original[i, j] for i, j in proof[0] if j < m]
        retained = seed+[cheapest[i][1] for i, j in proof[0] if m <= j < m+k]
        require(len(retained) == len(set(retained)) == r+k, 'core size')
        l = e | filler | sum(retained)
        option = (sum(value[f] for f in units(l)), l, seed)
        if best is None or option < best:
            best = option
    require(best is not None, 'no affordable core')
    return best[1], best[2], records


def upper(window, t, d, s, value):
    """Use positive optional edges only. Bound by the sum of the remaining values."""
    h = window.h
    choices = sorted((f for f in units(window.z ^ h) if value[f] > 0),
                     key=lambda f: -value[f])
    total = sum(value[f] for f in choices)

    def span(g):
        a = t+d-min((t+d)//2, window.number(g))
        b = min(g.bit_count()+d, s)
        return (a, b) if a <= b and window.incident(g).bit_count() >= t else None

    ref = span(h)
    best, u = 0, h
    stack = [(h, 0, 0, total)]
    while stack:
        g, i, taken, left = stack.pop()
        if taken+left <= best or span(g) != ref:
            continue
        if taken > best:
            best, u = taken, g
        if i < len(choices):
            f = choices[i]
            stack.append((g, i+1, taken, left-value[f]))
            stack.append((g | f, i+1, taken+value[f], left-value[f]))
    # The last selected value is the smallest. Crossing the optimum for
    # the first time gives an inclusion-minimal overweight subset.
    records = []
    stack = [(h, 0, 0, total)]
    while stack:
        g, i, taken, left = stack.pop()
        if taken > best:
            require(span(g) != ref, 'missed upper candidate')
            records.append([g, window.proofs[g]])
        elif taken+left > best:
            f = choices[i]
            stack.append((g, i+1, taken, left-value[f]))
            stack.append((g | f, i+1, taken+value[f], left-value[f]))
    return u, window.proofs[u], records


def issue(window, t, d, s, weights):
    """One signed optimum and its certificates. Window stores the validated masks."""
    require(type(weights) is tuple and len(weights) == len(window.bits)
            and all(type(x) is int for x in weights), 'weights')
    require(all(type(x) is int and x >= 0 for x in (t, d, s))
            and 2 <= t <= window.n, 'quotas')
    value = dict(zip(window.bits, weights, strict=True))
    l, seed, branches = lower(window, t, d, s, value)
    u, top, cuts = upper(window, t, d, s, value)
    return [l, u, window.proofs[window.h], seed, branches, top, cuts]


def issue_range(window, b, p, q, low, high, weights):
    chosen, d = reduce_query(window, b, p, q, low, high)
    return [chosen.z, d, issue(chosen, b-d, d, high, weights)]
