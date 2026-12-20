"""Compute one matching-limited profile with no dense subset array.

With a strict upper threshold, emit the least table in the prefix proof format.
"""
from functools import cache
from itertools import combinations
from math import comb


def trial_bound(n, j):
    """Count encodings by residual charge, skipped labels and chosen labels."""
    return sum(comb(a+b, a) * comb(n, a+b+1)
               for h in range(j+1) for a in range(2*(j-h)+1)
               for b in range(2*h+1))


def sharp(n, j):
    """Exact maximum before the charge and mandatory-cut tests on each trial."""
    return sum(comb(r+a-1, a) * comb(r-1, b)
               for h in range(j+1) for a in range(2*(j-h)+1)
               for b in range(2*h+1)
               for r in range(max(2*h, b+1), n-a-int(a > j-h)+1))


def advance(x, j, m=None):
    """Return (attaining graph or None, active records, statistics).

    With threshold m, a graph is returned only if its size is at least m.
    """
    n, a, z = x.n, x.installed, x.allowed
    if type(j) is not int or j < 0 or j > n//2:
        raise ValueError('matching bound')
    if m is not None and (type(m) is not int or not 0 <= m <= z.bit_count()):
        raise ValueError('threshold')
    full = (1 << n)-1
    vertices = [1 << i for i in range(n)]
    edges = [(1 << k, u | v) for k, (u, v) in enumerate(combinations(vertices, 2))
             if z >> k & 1]

    @cache
    def induced(r):
        return sum(edge for edge, pair in edges if pair & ~r == 0)

    scores = {}
    predecessor = {}
    layers = [[] for _ in range(n+1)]

    def offer(r, h, prefix, previous):
        if h > r.bit_count()//2:
            return
        if m is not None:
            if prefix + induced(r).bit_count() < m:
                return
            prefix = min(prefix, m)
        key = r, h
        if key not in scores:
            position = (r & -r).bit_length()-1 if r else n
            layers[position].append(key)
        if scores.get(key, -1) < prefix:
            scores[key] = prefix
            predecessor[key] = previous

    for size in range(j+1):
        for separator in combinations(vertices, size):
            r = full ^ sum(separator)
            for h in range(j-size+1):
                offer(r, h, z.bit_count()-induced(r).bit_count(), None)

    trials = 0
    for i in range(n):
        pivot = 1 << i
        for r, h in layers[i]:
            remaining = [u for u in vertices[i+1:] if u & r]
            missing = n-i-1-len(remaining)
            if missing > 2*(j-h):
                raise ArithmeticError('skipped-label invariant')
            forced = induced(r) & a
            for b in range(min(2*h, len(remaining))+1):
                for tail in combinations(remaining, b):
                    trials += 1
                    block = pivot | sum(tail)
                    rest = r ^ block
                    k = h - (b+1)//2
                    if k > rest.bit_count()//2:
                        continue
                    if forced & ~(induced(block) | induced(rest)):
                        continue
                    offer(rest, k, scores[r, h]+induced(block).bit_count(), (r, h))

    ceiling = trial_bound(n, j)
    maximum = sharp(n, j)
    if trials > maximum or maximum > ceiling or (m is None and not a and trials != maximum):
        raise ArithmeticError('trial count')
    graph = None
    if (0, 0) in scores:
        graph = 0
        key = (0, 0)
        while predecessor[key] is not None:
            prev = predecessor[key]
            graph |= induced(key[0] ^ prev[0])
            key = prev
        graph |= z ^ induced(key[0])
        if a & ~graph or graph & ~z or (graph.bit_count() if m is None else m) != scores[0, 0]:
            raise ArithmeticError('reconstruction')
        if m is not None and graph.bit_count() < m:
            raise ArithmeticError('insufficient size')
    records = [[r, h, val] for (r, h), val in sorted(scores.items())]
    report = dict(states=len(records), trials=trials, maximum=maximum, bound=ceiling)
    induced.cache_clear()
    return graph, records, report
