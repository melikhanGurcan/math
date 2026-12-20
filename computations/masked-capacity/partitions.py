"""Matching-limited profile from ordered set partitions by inclusion and exclusion.

This implementation supplies values only. Arithmetic is exact. High polynomial
factors usually make the direct subset recurrence cheaper for small n.
"""
from itertools import combinations


def matching_sizes(x):
    n, a, z = x.n, x.installed, x.allowed
    vs = 1 << n
    blocks = []
    inside = []
    required = []
    labels = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    for r in range(vs):
        local = sum(1 << e for e, pair in enumerate(labels) if (pair | r) == r)
        m, f = (local & z).bit_count(), (local & a).bit_count()
        inside.append(m)
        required.append(f)
        k = r.bit_count()
        blocks.append({(k, k // 2, m, f): 1} if k else {})

    # Zeta transform over labels, then geometric series in polynomials.
    for bit in range(n):
        b = 1 << bit
        for r, pol in enumerate(blocks):
            if r & b:
                for key, num in blocks[r ^ b].items():
                    pol[key] = pol.get(key, 0) + num
    for r, pol in enumerate(blocks):
        # With no constant term, 1 + F + ... + F^n follows by first-block
        # recurrence, using only terms of degree at most n in label count.
        seq = [{} for _ in range(n+1)]
        seq[0][(0, 0, 0)] = 1
        for length, terms in enumerate(seq):
            for (k, cost, edges, req), mult in pol.items():
                if k + length > n:
                    continue
                dest = seq[length+k]
                for (j, h, f), ways in terms.items():
                    key = j+cost, h+edges, f+req
                    dest[key] = dest.get(key, 0) + mult*ways
        blocks[r] = {(k, *key): w for k, table in enumerate(seq) for key, w in table.items()}

    # Mobius inversion eliminates uncovered labels.
    for bit in range(n):
        b = 1 << bit
        for r, pol in enumerate(blocks):
            if r & b:
                for key, num in blocks[r ^ b].items():
                    pol[key] = pol.get(key, 0) - num
    result = [-1] * (n // 2 + 1)
    for r, pol in enumerate(blocks):
        for (k, j, h, f), w in pol.items():
            if w < 0:
                raise ValueError('negative multiplicity')
            if w and k == r.bit_count() and f == required[r]:
                charge = n - k + j
                if charge <= n//2:
                    result[charge] = max(result[charge], z.bit_count() - inside[r] + h)
    for j in range(1, len(result)):
        result[j] = max(result[j], result[j-1])
    return result
