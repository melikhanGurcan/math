"""Produce widest count-preserving graph intervals and certificates."""
from functools import cache
from itertools import combinations
from types import SimpleNamespace

from blossom import perfect
from dual import verify
from frontier import advance
from stability import check_graphs, edges, require, units


def witness(n, graph):
    pairs = []
    indexed = enumerate(combinations(range(n), 2))
    proof = perfect(n, ((u, v, 0) for i, (u, v) in indexed if graph >> i & 1),
                    witness=pairs)
    cut, parts = proof if len(proof) == 2 else (0, [])
    return [pairs, cut, parts]


class Window:
    """Use one object for repeated queries around the same graph H."""
    def __init__(self, n, e, h, z):
        check_graphs(n, e, h, z)
        require(n >= 2, 'number of labels')
        self.n, self.e, self.h, self.z = n, e, h, z
        self.bits = edges(n)
        self.labels = {u: i for i, u in enumerate(units((1 << n)-1))}
        self.index = {tuple(sorted(self.labels[v] for v in units(b))): f
                      for f, b in self.bits.items()}
        self.proofs = {}
        self.cuts = {}
        self.lex = {}
        self.sweeps = {}
        self.rank = self.number(h)
        self.held = self.incident(e)
        self.used = self.incident(h)

    def number(self, g):
        if g not in self.proofs:
            self.proofs[g] = witness(self.n, g)
        return len(self.proofs[g][0])

    def incident(self, g):
        labels = 0
        for edge in units(g):
            labels |= self.bits[edge]
        return labels

    def lower(self, r, t):
        """Cheapest occupied edge count before filling the total-size quota."""
        if (r, t) in self.cuts:
            return self.cuts[r, t]
        require(0 <= r <= self.rank and (r == self.rank or 2*r+1 >= t),
                'matching quota')
        n, e, h = self.n, self.e, self.h
        graph = [(a, b, int(not e & f)) for (a, b), f in self.index.items() if f & h]
        for j in range(n-2*r):
            for i in range(n):
                cost = 0 if j < n-t or self.held >> i & 1 else 1
                graph.append((i, n+j, cost))
        payment = perfect(2*n-2*r, graph)
        require(len(payment) == 3, 'missing perfect matching')
        l = e | sum(self.index[i, j] for i, j in payment[0] if j < n)
        occupied = self.incident(l)
        for f in units(h ^ l):
            if occupied.bit_count() >= t:
                break
            if self.bits[f] & ~occupied:
                l |= f
                occupied |= self.bits[f]
        require(occupied.bit_count() >= t, 'incident quota')
        self.cuts[r, t] = l, payment
        return l, payment

    def overlap(self, r, t):
        """Independently minimize the pre-fill size by overlap, then incidence."""
        n = self.n
        require(type(t) is int and 2 <= t <= self.used.bit_count() and
                type(r) is int and 0 <= r <= self.rank and (r == self.rank or 2*r+1 >= t),
                'quota')
        if r not in self.lex:
            prices = [(i, j, (n+1)*int(not self.e & f)+(self.bits[f] & self.held).bit_count())
                      for (i, j), f in self.index.items() if f & self.h]
            prices += [(i, j, 0) for i in range(n) for j in range(n, 2*n-2*r)]
            proof = perfect(2*n-2*r, prices)
            require(verify(2*n-2*r, prices, proof) is not None, 'overlap matching')
            self.lex[r] = sum(self.index[i, j] for i, j in proof[0] if j < n)
        forced = self.lex[r] | self.e
        return forced.bit_count()+max(0, t-self.incident(forced).bit_count())

    def issue(self, t, d, s):
        """Return [lower, upper, rank(H), cost proof, rank(upper) or None, records]."""
        n, e, h, z = self.n, self.e, self.h, self.z
        require(all(type(x) is int and x >= 0 for x in (t, d, s)) and 2 <= t <= n, 'quota')
        b = t+d
        floor = (b+1)//2
        a = max(floor, b-self.rank)
        empty = self.used.bit_count() < t or a > s
        payment = None
        table = []
        if empty:
            l = e
            j = b-s-1
        elif h.bit_count()+d < s:
            return [h, h, self.proofs[h], None, None, []]
        else:
            j = b-a
            l, payment = self.lower(j, t)
            for f in units(h ^ l):
                if l.bit_count()+d >= s:
                    break
                l |= f
        if (s < floor or (not empty and a == floor)
                or (empty and self.incident(z).bit_count() < t) or self.number(z) <= j):
            u = z
        else:
            key = (j, t if empty else None)
            if key not in self.sweeps:
                instance = SimpleNamespace(n=n, installed=h, allowed=z)
                u = h
                if empty and self.used.bit_count() < t:
                    extra = t-1-self.used.bit_count()
                    unused = (1 << n)-1-self.used
                    for tail in combinations(units(unused), extra):
                        keep = self.used | sum(tail)
                        trial = sum(f for f in units(z) if not self.bits[f] & ~keep)
                        if trial.bit_count() > u.bit_count():
                            u = trial
                if self.rank <= j:
                    trial, _, _ = advance(instance, j)
                    if trial.bit_count() > u.bit_count():
                        u = trial
                    larger, table, _ = advance(instance, j, u.bit_count()+1)
                    require(larger is None, 'matching exclusion')
                self.sweeps[key] = u, table
            u, table = self.sweeps[key]
        self.number(u)
        return [l, u, self.proofs[h], payment, self.proofs[u] if u != h else None, table]

    def weighted(self, t, d, s, weights):
        """Return lower, upper, free weight for small nonnegative integer instances.

        The upper endpoint uses separator partitions. The lower endpoint uses
        a prefix of optional edges, label representatives and perfect matchings.
        """
        n, e, h, z = self.n, self.e, self.h, self.z
        require(type(weights) is tuple and len(weights) == len(self.bits)
                and all(type(v) is int and v >= 0 for v in weights), 'weights')
        require(all(type(x) is int and x >= 0 for x in (t, d, s)) and 2 <= t <= n, 'quota')
        cost = dict(zip(self.bits, weights, strict=True))
        full = (1 << n)-1
        b = t+d
        floor = (b+1)//2
        a = max(floor, b-self.rank)
        empty = self.used.bit_count() < t or a > s

        @cache
        def weight(mask):
            return sum(cost[f] for f in units(mask))

        @cache
        def inside(mask):
            return sum(f for f in units(z) if not self.bits[f] & ~mask)

        @cache
        def partition(mask, budget):
            if not mask:
                return 0
            anchor = mask & -mask
            best = None
            for count in range(min(2*budget, mask.bit_count()-1)+1):
                for rest in combinations(units(mask ^ anchor), count):
                    block = anchor | sum(rest)
                    tail = mask ^ block
                    if h & inside(mask) & ~(inside(block) | inside(tail)):
                        continue
                    child = partition(tail, budget-block.bit_count()//2)
                    if child is not None:
                        trial = inside(block) | child
                        if best is None or weight(trial) > weight(best):
                            best = trial
            return best

        def upper(j):
            if (s < floor or (not empty and a == floor)
                    or (empty and self.incident(z).bit_count() < t) or self.number(z) <= j):
                return z
            best = h
            if empty and self.used.bit_count() < t:
                for tail in combinations(units(full ^ self.used), t-1-self.used.bit_count()):
                    test = inside(self.used | sum(tail))
                    if weight(test) > weight(best):
                        best = test
            if self.rank <= j:
                for size in range(j+1):
                    for cut in combinations(units(full), size):
                        mask = full ^ sum(cut)
                        trial = partition(mask, j-size)
                        if trial is not None:
                            test = trial | (z ^ inside(mask))
                            if weight(test) > weight(best):
                                best = test
            return best

        def lower(r):
            # The required label representatives depend only on the matched
            # vertices. None belongs to any matching on that support.
            optional = sorted(units(h ^ e), key=cost.get)
            extra = {}
            for support in combinations(units(self.used), 2*r):
                mask = sum(support)
                touched = mask | self.held
                add = 0
                for f in optional:
                    if touched.bit_count() >= t:
                        break
                    if self.bits[f] & ~touched:
                        add |= f
                        touched |= self.bits[f]
                extra[mask] = add
            # For each prefix, keep one cheapest matching for every exact
            # number of matching edges outside the installed and prefix edges.
            best = h
            prefix = e

            @cache
            def pair(mask):
                if not mask:
                    return {0: 0}
                first = mask & -mask
                tab = {}
                for other in units(mask ^ first):
                    f = self.index[self.labels[first], self.labels[other]]
                    if not f & h:
                        continue
                    for count, tail in pair(mask ^ first ^ other).items():
                        more = f & ~prefix
                        index = count+int(bool(more))
                        trial = tail | more
                        if index not in tab or weight(trial) < weight(tab[index]):
                            tab[index] = trial
                return tab

            for next_edge in [0]+optional:
                prefix |= next_edge
                pair.cache_clear()
                for mask, representatives in extra.items():
                    forced = prefix | representatives
                    for count, supplement in pair(mask).items():
                        if forced.bit_count()+count+d < s:
                            continue
                        trial = forced | supplement
                        if weight(trial) < weight(best):
                            best = trial
            pair.cache_clear()
            return best

        if empty:
            l, u = e, upper(b-s-1)
        elif h.bit_count()+d < s:
            l = u = h
        else:
            l, u = lower(b-a), upper(b-a)
        result = l, u, weight(u ^ l)
        for table in (partition, weight, inside):
            table.cache_clear()
        return result
