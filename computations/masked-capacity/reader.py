"""Read [lower, records] for an already validated instance.

This file has no imports from the producer or other solvers. Integer bit order
is lexicographic on label pairs. Vertices use a separate n-bit mask.
"""
from itertools import combinations


def require(test, reason):
    if not test:
        raise ValueError(reason)


def integer(v, upper):
    require(type(v) is int and 0 <= v <= upper, "integer out of range")


def fields(v, length):
    require(type(v) is list and len(v) == length, "wrong number of fields")
    return v


class Reader:
    def __init__(self, x):
        n, a, z = x.n, x.installed, x.allowed
        self.mask = n, a, z
        self.whole = (1 << n)-1
        self.induced = {}
        self.edges = []
        edge = 1
        for i in range(n):
            for j in range(i+1, n):
                if z & edge:
                    self.edges.append((edge, 1 << i, 1 << j))
                edge <<= 1

    def inside(self, r):
        if r not in self.induced:
            self.induced[r] = sum(e for e, u, v in self.edges if u & r and v & r)
        return self.induced[r]

    def verify(self, x, proof):
        """Return the capacity or None. Malformed or false claims raise ValueError."""
        n, a, z = self.mask
        require((x.n, x.installed, x.allowed) == self.mask, 'mask mismatch')
        M = z.bit_count()
        B = x.t + x.d
        lower, records = fields(proof, 2)
        require(type(records) is list, 'record list')

        def gap(size):
            for q in range(min(size + x.d, x.s), (B+1)//2-1, -1):
                if q not in x.target:
                    return q
            return None

        if lower is None:
            capacity, m = None, a.bit_count()
        else:
            graph, cut = fields(lower, 2)
            integer(graph, z)
            require(a & ~graph == graph & ~z == 0, 'edge range')
            capacity = graph.bit_count()
            q = gap(capacity)
            if cut is None:
                used = 0
                for e, u, v in self.edges:
                    if graph & e:
                        used |= u | v
                require(q is None or used.bit_count() < x.t, 'missing lower proof')
            else:
                separator, blocks = fields(cut, 2)
                integer(separator, self.whole)
                require(q is not None and type(blocks) is list, 'unneeded or malformed cut')
                left = self.whole ^ separator
                charge = separator.bit_count()
                uncovered = graph & self.inside(left)
                for block in blocks:
                    integer(block, self.whole)
                    require(block and block & ~left == 0, 'invalid block')
                    left ^= block
                    charge += block.bit_count()//2
                    uncovered &= ~self.inside(block)
                require(left == uncovered == 0 and charge+q < B, 'lower cut')
            if capacity == M:
                require(not records, 'unused table')
                return M
            m = capacity + 1

        # Rule out every m-edge graph with too few incident vertices.
        q = gap(m)
        require(q is not None, 'no forbidden count')
        if (x.t-1)*(x.t-2)//2 >= m:
            for labels in combinations(range(n), x.t-1):
                z0 = self.inside(sum(1 << i for i in labels))
                require(a & ~z0 or z0.bit_count() < m, 'too few vertices')
        j = B-q-1
        if j < 0:
            require(not records, 'unused matching table')
            return capacity

        self.exclude(j, m, records)
        return capacity

    def exclude(self, j, m, records):
        """Rule out m or more edges with matching size at most j."""
        n, a, z = self.mask
        integer(m, z.bit_count())
        integer(j, n//2)
        require(type(records) is list, 'records')
        M = z.bit_count()
        # Each table value is an upper bound on the clipped score of prefixes.
        require(j < n//2, 'impossible matching demand')
        table = {}
        for record in records:
            r, h, p = fields(record, 3)
            integer(r, self.whole)
            integer(h, min(j, r.bit_count()//2))
            integer(p, m)
            require((r, h) not in table, 'duplicate')
            require(r != 0 and p + self.inside(r).bit_count() >= m, 'inactive or terminal')
            skipped = n - ((r & -r).bit_length()-1) - r.bit_count()
            require(skipped <= 2*(j-h), 'skipped-label invariant')
            table[r, h] = p

        def require_state(r, h, p):
            if h <= r.bit_count()//2 and p + self.inside(r).bit_count() >= m:
                require(table.get((r, h), -1) >= min(m, p), 'missing or too small')

        for size in range(j+1):
            for cut in combinations(range(n), size):
                r = self.whole ^ sum(1 << i for i in cut)
                for h in range(j-size+1):
                    require_state(r, h, M-self.inside(r).bit_count())
        for (r, h), p in table.items():
            v = [i for i in range(n) if r & (1 << i)]
            for count in range(min(len(v), 2*h+1)):
                for tail in combinations(v[1:], count):
                    block = (1 << v[0]) + sum(1 << i for i in tail)
                    rest = r ^ block
                    in_block = self.inside(block)
                    if a & self.inside(r) & ~in_block & ~self.inside(rest):
                        continue
                    require_state(rest, h-(count+1)//2, p+in_block.bit_count())
