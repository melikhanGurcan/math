"""Exact local capacities. Edge bits follow lexicographic unordered label pairs.

All masks are nonnegative integers. A returned graph is itself a bit mask.
None means the mandatory graph already violates the target. See README.md.
"""
from dataclasses import dataclass
from functools import cache
from itertools import combinations


def need(test, why):
    if not test:
        raise ValueError(why)


def bits(x):
    while x:
        bit = x & -x
        yield bit
        x ^= bit


def subsets(x):
    y = x
    while True:
        yield y
        if y == 0:
            return
        y = (y - 1) & x


@dataclass(frozen=True)
class Instance:
    n: int
    t: int
    d: int
    s: int
    target: frozenset
    installed: int
    allowed: int

    def __post_init__(self):
        need(all(type(w) is int and w >= 0 for w in
                 (self.n, self.t, self.d, self.s, self.installed, self.allowed)), 'integer')
        need(2 <= self.t <= self.n, 'label quota')
        need(self.installed & ~self.allowed == 0, 'mandatory edges outside mask')
        need(self.allowed.bit_length() <= self.n * (self.n - 1) // 2, 'edge out of range')
        need(type(self.target) is frozenset and all(type(w) is int and w >= 0
                                                   for w in self.target), 'invalid target')

    def forbidden(self, size):
        q = min(size + self.d, self.s)
        lo = (self.t + self.d + 1) // 2
        while q >= lo and q in self.target:
            q -= 1
        return q if q >= lo else None


def trim(h, installed, size):
    need(installed & ~h == 0 and installed.bit_count() <= size <= h.bit_count(), 'trim')
    for e in bits(h ^ installed):
        if h.bit_count() == size:
            break
        h ^= e
    return h


class Profiles:
    """All incident-label and matching caps for one installed and allowed pair."""
    def __init__(self, x):
        n, a, z = x.n, x.installed, x.allowed
        self.signature = n, a, z
        self.cuts = self.joins = 0
        full = (1 << n) - 1
        pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        inside = [0] * (1 << n)
        sparse = [None] * (n + 1)
        small_matching = [None] * (n // 2 + 1)

        def add(table, k, graph):
            if table[k] is None or table[k].bit_count() < graph.bit_count():
                table[k] = graph

        for r in range(full + 1):
            h = sum(e for e in bits(z) if pairs[e.bit_length()-1] & ~r == 0)
            inside[r] = h
            if a & ~h == 0:
                add(sparse, r.bit_count(), h)

        # For each remaining set, keep one densest partition for every exact
        # sum of floor(block size / 2). The separator is outside this set.
        table = [{0: 0}]
        for r in range(1, full + 1):
            part = {}
            pivot = r & -r
            for tail in subsets(r ^ pivot):
                self.cuts += 1
                block = r ^ tail
                keep = inside[block]
                if a & inside[r] & ~(keep | inside[tail]):
                    continue
                cost = block.bit_count() // 2
                for j, rest in table[tail].items():
                    self.joins += 1
                    k, h = cost + j, keep | rest
                    if k not in part or h.bit_count() > part[k].bit_count():
                        part[k] = h
            table.append(part)

        for r, part in enumerate(table):
            touch = z ^ inside[r]
            for j, h in part.items():
                k = n - r.bit_count() + j
                if k <= n // 2:
                    add(small_matching, k, h | touch)
        for tab in (small_matching, sparse):
            for j in range(1, len(tab)):
                if tab[j-1] is not None:
                    add(tab, j, tab[j-1])
        self.sparse = sparse
        self.small_matching = small_matching

    def limited(self, x, q):
        # Densest graph omitting the incident quota or the matching quota.
        j = x.t + x.d - q - 1
        h = self.sparse[x.t - 1]
        if j >= 0:
            g = self.small_matching[min(j, x.n // 2)]
            if g is not None and (h is None or g.bit_count() > h.bit_count()):
                return g
        return h

    def query(self, x):
        """An optimum graph, the crossing and at most two critical forbidden counts."""
        need(self.signature == (x.n, x.installed, x.allowed), 'wrong mask')

        def w(q):
            h = self.limited(x, q)
            return h.bit_count() if h is not None else -1

        n0 = x.allowed.bit_count()
        lo, hi = (x.t + x.d + 1) // 2, n0 + x.d
        left, right = lo, hi + 1
        while left < right:
            mid = (left + right) // 2
            if max(mid - x.d, 0) >= w(mid) + 1:
                right = mid
            else:
                left = mid + 1
        crossing = left
        hi = min(hi, x.s)
        candidates = []
        q = min(hi, crossing - 1)
        while q >= lo and q in x.target:
            q -= 1
        if q >= lo:
            candidates.append(q)
        q = crossing
        while q <= hi and q in x.target:
            q += 1
        if q <= hi:
            candidates.append(q)

        m = min([n0] + [max(q - x.d - 1, w(q)) for q in candidates])
        if m < x.installed.bit_count():
            return None, crossing, candidates
        q = x.forbidden(m)
        h = x.allowed if q is None else self.limited(x, q)
        need(h is not None, 'missing optimum')
        return trim(h, x.installed, m), crossing, candidates


def endpoints(n):
    return [(1 << a) | (1 << b) for a, b in combinations(range(n), 2)]


def matching(vertices, adjacency):
    @cache
    def solve(r):
        if not r:
            return 0
        v = r & -r
        rest = r ^ v
        value = solve(rest)
        for w in bits(adjacency[v] & rest):
            value = max(value, 1 + solve(rest ^ w))
            if value == r.bit_count() // 2:
                break
        return value
    value = solve(vertices)
    solve.cache_clear()
    return value


def graph_info(h, ends):
    adj, v = {}, 0
    for e in bits(h):
        pair = ends[e.bit_length()-1]
        p = pair & -pair
        q = pair ^ p
        adj[p] = adj.get(p, 0) | q
        adj[q] = adj.get(q, 0) | p
        v |= pair
    return v, adj


def search(x):
    """Return [attained mask, upper-bound tree] plus counts, using the q cutoff."""
    ends = endpoints(x.n)
    b = x.t + x.d
    best = x.installed
    stats = dict(nodes=0, splits=0, packed=0, blocked=0, largest_pack=0, width=0)

    @cache
    def unsafe(h):
        q = x.forbidden(h.bit_count())
        if q is None:
            return False
        v, adj = graph_info(h, ends)
        return v.bit_count() >= x.t and (q >= b or matching(v, adj) >= b - q)

    def visit(a, u):
        nonlocal best
        stats['nodes'] += 1
        if u.bit_count() <= best.bit_count():
            return ['size']
        if unsafe(a):
            stats['blocked'] += 1
            return ['blocked']
        if not unsafe(u):
            best = u
            return ['size']

        pack = []
        rest = u
        while unsafe(rest):
            w = rest
            for e in bits(rest):
                if unsafe(w ^ e):
                    w ^= e
            pack.append(w)
            stats['largest_pack'] = max(stats['largest_pack'], len(pack))
            choices = w & ~a
            need(choices != 0, 'forced conflict')
            rest &= ~choices
            if u.bit_count() - len(pack) <= best.bit_count():
                stats['packed'] += 1
                return ['pack', pack]
        if rest.bit_count() > best.bit_count():
            best = rest
        w = pack[0]
        order = list(bits(w & ~a))
        stats['splits'] += 1
        stats['width'] = max(stats['width'], len(order))
        children = []
        for edge in order:
            children.append(visit(a, u ^ edge))
            a |= edge
        return ['split', w, children]

    if unsafe(best):
        proof = [None, ['blocked']]
    else:
        for order in (list(bits(x.allowed ^ x.installed)), list(bits(x.allowed ^ x.installed))[::-1]):
            h = x.installed
            for e in order:
                if not unsafe(h | e):
                    h |= e
            if h.bit_count() > best.bit_count():
                best = h
        tree = visit(x.installed, x.allowed)
        proof = [best, tree]
    stats['distinct_masks'] = unsafe.cache_info().misses
    unsafe.cache_clear()
    return proof, stats


def verify(x, proof):
    """Check a JSON-compatible tree using the interval formula, without the optimizer."""
    ends = endpoints(x.n)

    @cache
    def safe(h):
        v, adj = graph_info(h, ends)
        if v.bit_count() < x.t:
            return True
        b = x.t + x.d
        low = b - min(min(b, v.bit_count()) // 2, matching(v, adj))
        high = min(x.s, h.bit_count() + x.d)
        return all(q in x.target for q in range(low, high + 1))

    def mask(w, u):
        need(type(w) is int and w >= 0 and w & ~u == 0, 'invalid mask')

    def check(a, u, node):
        need(type(node) is list and node, 'tree')
        if node == ['size']:
            need(u.bit_count() <= bound, 'size')
        elif node == ['blocked']:
            need(not safe(a), 'blocked')
        elif node[0] == 'pack':
            need(len(node) == 2 and type(node[1]) is list and node[1], 'pack shape')
            used = 0
            for w in node[1]:
                mask(w, u)
                edges = w & ~a
                need(not safe(w) and edges != 0 and not used & edges, 'bad pack')
                used |= edges
            need(u.bit_count() - len(node[1]) <= bound, 'packing bound')
        else:
            need(node[0] == 'split' and len(node) == 3 and type(node[2]) is list, 'split shape')
            w = node[1]
            mask(w, u)
            edges = w & ~a
            need(not safe(w) and edges and edges.bit_count() == len(node[2]), 'bad split')
            for e, child in zip(bits(edges), node[2], strict=True):
                check(a, u ^ e, child)
                a |= e

    need(type(proof) is list and len(proof) == 2, 'proof shape')
    h, tree = proof
    if h is None:
        need(tree == ['blocked'] and not safe(x.installed), 'no feasible slot')
        return None
    mask(h, x.allowed)
    need(x.installed & ~h == 0 and safe(h), 'bad lower witness')
    bound = h.bit_count()
    check(x.installed, x.allowed, tree)
    safe.cache_clear()
    return bound
