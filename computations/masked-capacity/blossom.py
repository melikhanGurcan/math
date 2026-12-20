"""A primal-dual algorithm for minimum-cost perfect matching.

Costs are nonnegative integers. Input edges are (i, j, cost) with i < j.
Vertices are consecutive from zero. A part is the bit mask of its vertices.
The stored dual quantities are doubled. See the odd-cut reader in dual.py.
"""


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def perfect(n, edges, stats=None, witness=None):
    """Return [pairs, potentials, odd cuts] or a failure proof [separator, odd sets].

    All tight paths use original vertex indices, including when their endpoints
    belong to contracted parts. An odd cycle remembers its children and the
    connecting edges in cyclic order. Only top-level parts enter a search.
    An optional witness list receives a maximum cardinality matching.
    """
    if type(n) is not int or n < 0:
        raise ValueError('vertex count')
    edges = list(edges)
    seen = set()
    for i, j, price in edges:
        if not all(type(k) is int for k in (i, j, price)) or not 0 <= i < j < n or price < 0:
            raise ValueError('edge data')
        if (i, j) in seen:
            raise ValueError('duplicate edge')
        seen.add((i, j))
    counts = dict(augment=0, shrink=0, nested=0, expand=0, steps=0)
    if stats is not None:
        stats.update(counts)

    # Odd sets form a nested family. Each active nonsingleton part is a cycle.
    owner = [1 << i for i in range(n)]
    dual = {p: 0 for p in owner}
    slack = [2*c for _, _, c in edges]
    cycle = {}
    mate = [None]*n

    def part_at(parts, x):
        return next(i for i, mask in enumerate(parts) if mask >> x & 1)

    def fill(part, port):
        """Pair every vertex in part except port, using stored tight edges."""
        if part not in cycle:
            check(part == 1 << port, 'base')
            return
        parts, links = cycle[part]
        k = part_at(parts, port)
        fill(parts[k], port)
        for offset in range(1, len(parts), 2):
            v = (k+offset) % len(parts)
            i, j = links[v]
            fill(parts[v], i)
            fill(parts[(v+1) % len(parts)], j)
            mate[i], mate[j] = j, i

    def chain(part):
        """Trace a forest branch from its tip to the root."""
        path = [part]
        while parent[path[-1]] is not None:
            path.append(owner[parent[path[-1]][0]])
        return path

    def outward(path):
        return [parent[p] for p in reversed(path)]

    def inward(path):
        return [(parent[p][1], parent[p][0]) for p in path]

    def connect(i, j):
        """Use a tight edge between two outer parts. Return True on growth of the matching."""
        p, q = chain(owner[i]), chain(owner[j])
        if p[-1] != q[-1]:
            path = outward(p[:-1]) + [(i, j)] + inward(q[:-1])
            for a, b in path[::2]:
                fill(owner[a], a)
                fill(owner[b], b)
                mate[a], mate[b] = b, a
            counts['augment'] += 1
            return True

        # The last common ancestor is outer since each inner part has one child.
        while p and q and p[-1] == q[-1]:
            common = p.pop()
            q.pop()
        parts = [common] + p[::-1] + q
        links = outward(p) + [(i, j)] + inward(q)
        check(len(parts) == len(links) and len(parts) >= 3 and len(parts) % 2, 'odd cycle')
        merged = sum(parts)
        check(merged not in dual, 'active set')
        dual[merged] = 0
        cycle[merged] = (parts, links)
        counts['shrink'] += 1
        counts['nested'] += any(part in cycle for part in parts)
        parent[merged] = parent[common]
        sign[merged] = 1
        for part in parts:
            del sign[part], parent[part]
        for u in members(merged):
            owner[u] = merged
        return False

    def expand(part):
        """Restore the unique even arc through an inner zero-price cycle."""
        start = parent.pop(part)
        del sign[part], dual[part]
        parts, links = cycle.pop(part)
        k = part_at(parts, start[1])
        v = part_at(parts, external(part)[0])
        for child in parts:
            for u in members(child):
                owner[u] = child
        # Children off the arc become unseen. They are matched in pairs.
        length = len(parts)
        forward = (v-k) % length
        steps = forward if forward % 2 == 0 else length-forward
        edge = start
        for distance in range(steps+1):
            child = parts[k]
            parent[child] = edge
            sign[child] = (-1 if distance % 2 == 0 else 1)
            if distance == steps:
                break
            if forward == steps:
                edge = links[k]
                k = (k+1) % length
            else:
                k = (k-1) % length
                edge = links[k][::-1]
        check(k == v, 'arc')
        counts['expand'] += 1

    def external(part):
        """Find the unique matched edge leaving a matched part."""
        for v in members(part):
            u = mate[v]
            if u is not None and owner[u] != part:
                return v, u
        raise ArithmeticError('absent external mate')

    def status(i):
        return sign.get(owner[i], 0)

    while any(u is None for u in mate):
        # Forest signs are +1 outer, -1 inner and 0 unseen.
        parent = {owner[i]: None for i in range(n) if mate[i] is None}
        sign = dict.fromkeys(parent, 1)
        augmented = False
        while True:
            step = None
            for k, (i, j, _) in enumerate(edges):
                if owner[i] == owner[j]:
                    continue
                rate = status(i)+status(j)
                if rate <= 0:
                    continue
                if slack[k]:
                    check(slack[k] > 0 and slack[k] % rate == 0, 'dual parity')
                    delta = slack[k]//rate
                    step = delta if step is None else min(delta, step)
                    continue
                if rate == 1:
                    if status(i) != 1:
                        i, j = j, i
                    a, b = external(owner[j])
                    check(owner[b] not in sign, 'mate already in forest')
                    parent[owner[j]], sign[owner[j]] = (i, j), -1
                    parent[owner[b]], sign[owner[b]] = (a, b), 1
                else:
                    augmented = connect(i, j)
                # A new forest edge or contraction changes the available moves.
                break
            else:
                inner = [p for p in sign if sign[p] < 0 and p in cycle]
                if inner:
                    target = min(inner, key=dual.get)
                    if not dual[target]:
                        expand(target)
                        continue
                    step = dual[target] if step is None else min(step, dual[target])
                if step is None:
                    if stats is not None:
                        stats.update(counts)
                    # All neighbors of these disjoint odd sets outside their
                    # own set are in the inner singleton separator.
                    separator = sum(p for p in sign if sign[p] == -1)
                    groups = sorted(p for p in sign if sign[p] == 1)
                    if witness is not None:
                        witness[:] = [[i, j] for i, j in enumerate(mate)
                                      if j is not None and i < j]
                    return [separator, groups]
                counts['steps'] += 1
                for part, direction in sign.items():
                    dual[part] += direction*step
                for k, (a, b, _) in enumerate(edges):
                    if owner[a] != owner[b]:
                        slack[k] -= (status(a)+status(b))*step
                continue
            if augmented:
                break

    pairs = [[i, j] for i, j in enumerate(mate) if i < j]
    if witness is not None:
        witness[:] = pairs
    potentials = [dual[1 << i] for i in range(n)]
    cuts = [[p, dual[p]] for p in sorted(cycle) if dual[p]]
    if stats is not None:
        stats.update(counts)
    return [pairs, potentials, cuts]
