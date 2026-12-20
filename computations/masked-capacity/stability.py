"""Independent switches of optional edges in local delay groups.

The two endpoint objectives are matching size and the full set of contributed
counts. All graphs use the edge order of solver.Instance.
"""
from functools import cache
from itertools import combinations

from frontier import advance
from solver import Instance, Profiles


def require(condition, message):
    if not condition:
        raise ValueError(message)


def units(mask):
    while mask:
        u = mask & -mask
        mask ^= u
        yield u


def edges(n):
    return {1 << i: (1 << u) | (1 << v)
            for i, (u, v) in enumerate(combinations(range(n), 2))}


def check_graphs(n, *graphs):
    require(type(n) is int and n >= 0, 'label count')
    previous = 0
    for g in graphs:
        require(type(g) is int and g >= 0 and g.bit_length() <= n*(n-1)//2,
                'edge mask')
        require(not previous & ~g, 'graph order')
        previous = g


def verify(n, lower, upper, proof):
    """Check that every graph between the endpoints has the same matching size."""
    check_graphs(n, lower, upper)
    require(type(proof) is list and len(proof) == 3, 'witness')
    matching, cut, blocks = proof
    check_graphs(n, matching, lower)
    all_labels = (1 << n)-1
    require(type(cut) is int and 0 <= cut <= all_labels, 'separator')
    require(type(blocks) is list, 'block list')
    pairs = edges(n)
    seen = 0
    for e in units(matching):
        require(not seen & pairs[e], 'matching')
        seen |= pairs[e]
    covered = cut
    charge = cut.bit_count()
    for block in blocks:
        require(type(block) is int and 0 < block <= all_labels and not block & covered,
                'block')
        covered |= block
        charge += block.bit_count()//2
    require(covered == all_labels, 'partition')
    for e in units(upper):
        pair = pairs[e]
        require(pair & cut or any(pair & b == pair for b in blocks), 'crossing')
    require(matching.bit_count() == charge, 'unequal bounds')
    return charge


class Graph:
    """Maximum matchings on induced vertex sets, with explicit barrier extraction."""
    def __init__(self, n, h):
        check_graphs(n, h)
        self.n, self.h = n, h
        self.full = (1 << n)-1
        self.pairs = edges(n)
        self.adj = {u: {} for u in units(self.full)}
        self.matched = {0: 0}
        self.used = 0
        for e in units(h):
            u, v = units(self.pairs[e])
            self.adj[u][v] = self.adj[v][u] = e
            self.used |= u | v

    def match(self, r):
        if r not in self.matched:
            u = r & -r
            rest = r ^ u
            result = self.match(rest)
            for v, edge in self.adj[u].items():
                if rest & v:
                    other = self.match(rest ^ v) | edge
                    if other.bit_count() > result.bit_count():
                        result = other
            self.matched[r] = result
        return self.matched[r]

    def proof(self):
        """Remove essential vertices, then use connected components."""
        whole = self.match(self.full)
        r = self.full
        while r:
            k = self.match(r).bit_count()
            essential = next((u for u in units(r)
                              if self.match(r ^ u).bit_count() < k), None)
            if essential is None:
                break
            r ^= essential
        cut = self.full ^ r
        blocks = []
        while r:
            block = fringe = r & -r
            while fringe:
                u = fringe & -fringe
                fringe ^= u
                for v in self.adj[u]:
                    if v & r and not v & block:
                        block |= v
                        fringe |= v
            r ^= block
            blocks.append(block)
        result = [whole, cut, blocks]
        verify(self.n, self.h, self.h, result)
        return result


class Stability:
    """Fix E <= H <= Z. Return lower and upper graph masks around H."""
    def __init__(self, n, e, h, z):
        check_graphs(n, e, h, z)
        require(n >= 2, 'at least two labels for a local query')
        self.n, self.e, self.h, self.z = n, e, h, z
        self.graph = graph = Graph(n, h)
        self.k = graph.match(graph.full).bit_count()
        self.mandatory = 0
        for f in units(e):
            self.mandatory |= graph.pairs[f]
        self.perfect = {0: 0}
        self.bounds = {}
        self.ceiling = None
        self.profiles = None

    def _best(self, v):
        """Cheapest perfect matching on v, counting only nonmandatory edges."""
        if v not in self.perfect:
            u = v & -v
            best = None
            for w, edge in self.graph.adj[u].items():
                if v & w:
                    rest = self._best(v ^ u ^ w)
                    if rest is not None:
                        m = edge | rest
                        if best is None or (m & ~self.e).bit_count() < (best & ~self.e).bit_count():
                            best = m
            self.perfect[v] = best
        return self.perfect[v]

    def _floor(self, r, t):
        """Attain r matching edges and at least t incident labels."""
        if (r, t) not in self.bounds:
            require(r == self.k or 2*r+1 >= t, 'outside the one-label deficit rule')
            require(self.graph.used.bit_count() >= t, 'incident quota')
            candidates = []
            for support in combinations(units(self.graph.used), 2*r):
                v = sum(support)
                m = self._best(v)
                if m is None:
                    continue
                used = v | self.mandatory
                missing = max(0, t-used.bit_count())
                candidates.append(((self.e | m).bit_count()+missing, m, used))
            size, matched, used = min(candidates)
            lower = self.e | matched
            for f in units(self.h ^ lower):
                if used.bit_count() >= t:
                    break
                if self.graph.pairs[f] & ~used:
                    lower |= f
                    used |= self.graph.pairs[f]
            require(lower.bit_count() == size and used.bit_count() >= t, 'lower graph')
            self.bounds[r, t] = lower, matched
        return self.bounds[r, t]

    def _ceiling(self):
        if self.ceiling is None:
            x = Instance(self.n, 2, 0, 0, frozenset(), self.h, self.z)
            self.ceiling = advance(x, self.k)[0]
            require(self.ceiling is not None, 'no upper graph')
        return self.ceiling

    def matching(self):
        """Give a widest interval and a single proof of uniform matching size."""
        lower, m = self._floor(self.k, 0)
        upper = self._ceiling()
        _, cut, blocks = Graph(self.n, upper).proof()
        proof = [m, cut, blocks]
        require(verify(self.n, lower, upper, proof) == self.k, 'matching size')
        return lower, upper, proof

    def weighted(self, weights):
        """Maximize the free weight preserving matching size, for integer weights."""
        require(type(weights) is tuple and len(weights) == len(self.graph.pairs)
                and all(type(v) is int and v >= 0 for v in weights), 'edge weights')
        whole = self.graph.full

        @cache
        def weight(mask):
            return sum(weights[f.bit_length()-1] for f in units(mask))

        @cache
        def cheapest(v, k):
            if not k:
                return 0, 0
            if v.bit_count() < 2*k:
                return None
            u = v & -v
            best = cheapest(v ^ u, k)
            for w, edge in self.graph.adj[u].items():
                if v & w:
                    child = cheapest(v ^ u ^ w, k-1)
                    if child is not None:
                        cost = child[0]+weight(edge & ~self.e)
                        if best is None or cost < best[0]:
                            best = cost, child[1] | edge
            return best

        @cache
        def inside(v):
            return sum(f for f in units(self.z) if not self.graph.pairs[f] & ~v)

        @cache
        def best(v, k):
            if not v:
                return 0, 0, ()
            answer = None
            pivot = v & -v
            others = v ^ pivot
            for nr in range(min(2*k, others.bit_count())+1):
                for group in combinations(units(others), nr):
                    block = pivot | sum(group)
                    rest = v ^ block
                    if self.h & inside(v) & ~(inside(block) | inside(rest)):
                        continue
                    child = best(rest, k-block.bit_count()//2)
                    if child is not None:
                        total = weight(inside(block))+child[0]
                        if answer is None or total > answer[0]:
                            answer = total, inside(block) | child[1], (block,)+child[2]
            return answer

        winner = None
        for size in range(self.k+1):
            for sep in combinations(units(whole), size):
                cut = sum(sep)
                solution = best(whole ^ cut, self.k-size)
                if solution is None:
                    continue
                graph = solution[1] | (self.z ^ inside(whole ^ cut))
                if winner is None or weight(graph) > winner[0]:
                    winner = weight(graph), graph, cut, list(solution[2])
        cost, matching = cheapest(whole, self.k)
        require(winner is not None, 'no weighted extension')
        value, upper, cut, blocks = winner
        lower = self.e | matching
        proof = [matching, cut, blocks]
        require(verify(self.n, lower, upper, proof) == self.k, 'weighted matching')
        width = weight(upper ^ lower)
        require(width+cost+weight(self.e) == value, 'weighted width')
        for f in (weight, cheapest, inside, best):
            f.cache_clear()
        return lower, upper, proof, width

    def counts(self, t, d, s):
        """Preserve every contributed count for the same t, d, s."""
        x = Instance(self.n, t, d, s, frozenset(), self.h, self.z)
        b = t+d
        left = max((b+1)//2, b-self.k)
        right = min(s, self.h.bit_count()+d)
        if self.graph.used.bit_count() < t or left > right:
            if self.profiles is None:
                self.profiles = Profiles(x)
            upper = self.profiles.query(x)[0]
            require(upper is not None, 'empty contribution')
            return self.e, upper
        if right < s:
            return self.h, self.h
        lower, _ = self._floor(b-left, t)
        for f in units(self.h ^ lower):
            if lower.bit_count()+d >= s:
                break
            lower |= f
        return lower, self._ceiling() if left > (b+1)//2 else self.z
