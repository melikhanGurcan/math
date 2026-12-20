"""Check the doubled perfect matching certificate without solving a matching."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(record, size):
    require(type(record) is list and len(record) == size, 'record length')
    return record


def verify(n, edges, proof):
    """Return the minimum price or None for certified impossibility."""
    require(type(n) is int and n >= 0, 'size')
    prices = {}
    for i, j, cost in edges:
        require(all(type(v) is int for v in (i, j, cost)), 'edge type')
        require(0 <= i < j < n and cost >= 0 and (i, j) not in prices, 'edge data')
        prices[i, j] = cost
    if type(proof) is list and len(proof) == 2:
        separator, parts = proof
        require(type(separator) is int and 0 <= separator < 1 << n, 'separator')
        require(type(parts) is list and len(parts) > separator.bit_count(), 'deficit')
        covered = separator
        for part in parts:
            require(type(part) is int and 0 < part < 1 << n and part.bit_count() % 2
                    and not covered & part, 'odd component')
            covered |= part
            for i, j in prices:
                if not (separator >> i | separator >> j) & 1:
                    require(not (part >> i ^ part >> j) & 1, 'crossing edge')
        return None
    require(not n % 2, 'even order')
    pairs, y, cuts = fields(proof, 3)
    fields(y, n)
    fields(pairs, n//2)
    require(all(type(v) is int for v in y) and type(cuts) is list, 'dual fields')
    used = set()
    total = 0
    for pair in pairs:
        i, j = fields(pair, 2)
        require(type(i) is int and type(j) is int and (i, j) in prices, 'edge')
        require(i not in used and j not in used, 'overlap')
        used.update([i, j])
        total += prices[i, j]
    bound = sum(y)
    active = set()
    for entry in cuts:
        group, value = fields(entry, 2)
        require(type(group) is int and 0 < group < 1 << n and group.bit_count() % 2,
                'odd set')
        require(type(value) is int and value > 0 and group not in active, 'odd price')
        active.add(group)
        bound += value
    for (i, j), cost in prices.items():
        crossed = sum(value for group, value in cuts if (group >> i ^ group >> j) & 1)
        require(y[i]+y[j]+crossed <= 2*cost, 'dual inequality')
    require(bound == 2*total, 'nonzero gap')
    return total
