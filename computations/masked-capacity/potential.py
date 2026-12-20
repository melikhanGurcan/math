"""Witnesses from exact partition costs and a sparse proof for one failed size.

The instance fields follow solver.Instance. The certificate reader is separate.
No graph matching subroutine or enumeration of optional edge masks is used here.
"""
from itertools import combinations
from frontier import advance


class Partitions:
    def __init__(self, x):
        n, a, z = x.n, x.installed, x.allowed
        self.mask = n, a, z
        self.all = (1 << n) - 1
        self.inside = []
        self.score = []
        self.labels = [None] * (n+1)
        self.limits = [None] * (n//2+1)
        self.best = [{0: (0, 0)}]
        ends = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        self.transitions = 0

        def add(tab, index, record):
            if tab[index] is None or tab[index][0] < record[0]:
                tab[index] = record

        for r in range(self.all+1):
            edges = sum(1 << i for i, pair in enumerate(ends) if pair & r == pair)
            self.inside.append(edges & z)
            self.score.append(self.inside[-1].bit_count())
            if a & ~edges == 0:
                add(self.labels, r.bit_count(), (self.score[-1], r))
        for r in range(1, self.all+1):
            row = {}
            for block, left, charge in self.moves(r):
                for h, (value, _) in self.best[left].items():
                    self.transitions += 1
                    k, score = h + charge, value + self.score[block]
                    if k not in row or score > row[k][0]:
                        row[k] = score, block
            self.best.append(row)
        for r, row in enumerate(self.best):
            outside = z.bit_count() - self.score[r]
            for h, (value, _) in row.items():
                index = n - r.bit_count() + h
                if index <= n//2:
                    add(self.limits, index, (outside+value, r, h))
        for tab in (self.labels, self.limits):
            for i in range(1, len(tab)):
                if tab[i-1] is not None:
                    add(tab, i, tab[i-1])

    def moves(self, r):
        """Every legal first block, then the complement and the charge."""
        required = self.mask[1] & self.inside[r]
        optional = r & (r-1)
        left = optional
        while True:
            block = r ^ left
            if required & ~(self.inside[left] | self.inside[block]) == 0:
                yield block, left, block.bit_count() // 2
            if not left:
                break
            left = (left-1) & optional

    def recover(self, r, h):
        """Read back a block list from the attaining transitions."""
        blocks = []
        edges = self.mask[2] ^ self.inside[r]
        while r:
            block = self.best[r][h][1]
            blocks.append(block)
            edges |= self.inside[block]
            r ^= block
            h -= block.bit_count() // 2
        if h:
            raise ArithmeticError('nonterminal state')
        return edges, blocks

    def issue(self, x):
        """Return [lower witness, prefix records]. Use the full gap scan."""
        if self.mask != (x.n, x.installed, x.allowed):
            raise ValueError('mask')
        a, z = x.installed, x.allowed
        b = x.t + x.d
        gaps = [q for q in range((b+1)//2, min(x.s, z.bit_count()+x.d)+1)
                if q not in x.target]
        thin = self.labels[x.t-1]

        def limit(q):
            j = b-q-1
            return None if j < 0 else self.limits[min(j, x.n//2)]

        def value(rec):
            return -1 if rec is None else rec[0]

        c = z.bit_count()
        for q in gaps:
            c = min(c, max(q-x.d-1, value(thin), value(limit(q))))
        lower = None
        if c >= a.bit_count():
            partition = None
            q = max((q for q in gaps if q <= c+x.d), default=None)
            if q is None:
                graph = z
            elif value(thin) >= c:
                graph = self.inside[thin[1]]
            else:
                _, r, h = limit(q)
                graph, blocks = self.recover(r, h)
                partition = [self.all ^ r, blocks]
            while graph.bit_count() > c:
                graph ^= (graph ^ a) & -(graph ^ a)
            lower = [graph, partition]
        proof = []
        if c < z.bit_count():
            m = max(a.bit_count(), c+1)
            q = max(q for q in gaps if q <= m+x.d)
            if q < b:
                violation, proof, _ = advance(x, b-q-1, m)
                if violation is not None:
                    raise ArithmeticError('a larger graph exists')
        return [lower, proof]
