"""Recreate the local-capacity comparisons using only the standard library."""
import json
from pathlib import Path
import sys
from itertools import combinations
from copy import deepcopy

sys.path.insert(0, str(Path(__file__).resolve().parent))
from solver import Instance, Profiles, need, search, verify
from partitions import matching_sizes


def size(h):
    return -1 if h is None else h.bit_count()


def small(n, full):
    # Independent enumeration of the sites used as pairs and as singletons.
    labels = list(combinations(range(n), 2))
    graphs = range(1 << len(labels))
    family = [[e for e in graphs if (e | z) == z] for z in graphs]
    inc = [len({v for i, edge in enumerate(labels) if h >> i & 1 for v in edge})
           for h in graphs]
    nu = [max(size(p) for p in family[h] if inc[p] == 2*size(p)) for h in graphs]
    raw = {}
    for t in range(2, n+1):
        for d in range(3):
            raw[t, d] = [frozenset(size(p) + j for p in family[h] for j in range(d+1)
                                   if inc[p] + j >= t + d) for h in graphs]
    stats = dict(labels=n, mask_pairs=0, queries=0, rejected=0, two=0,
                 tree_checks=0, edge_candidates=0, raw_graphs=0)
    for z in graphs:
        for a in family[z]:
            seed = Instance(n, n, 0, 0, frozenset(), a, z)
            y = Profiles(seed)
            stats['mask_pairs'] += 1
            family_az = [h for h in family[z] if (a | h) == h]
            limited = [max((size(h) for h in family_az if nu[h] <= j), default=-1)
                       for j in range(n//2 + 1)]
            sparse = [max((size(h) for h in family_az if inc[h] <= j), default=-1)
                      for j in range(n+1)]
            need(list(map(size, y.small_matching)) == limited == matching_sizes(seed), 'matching')
            need(list(map(size, y.sparse)) == sparse, 'incident')
            for (t, d), support in raw.items():
                for s in (range(size(z) + d + 2) if n <= 3 or full else [size(z) + d]):
                    visible = {h: frozenset(i for i in support[h] if i <= s)
                               for h in family_az}
                    stats['raw_graphs'] += len(family_az)
                    options = range((t + d + 1)//2, min(s, size(z) + d) + 1)
                    if n <= 3 or full:
                        targets = (frozenset(value for i, value in enumerate(options)
                                             if k >> i & 1) for k in range(1 << len(options)))
                    else:
                        targets = [visible[a]]
                    for target in targets:
                        x = Instance(n, t, d, s, target, a, z)
                        best = max((size(h) for h in family_az if visible[h] <= target), default=-1)
                        stats['queries'] += 1
                        stats['edge_candidates'] += len(family_az)
                        stats['rejected'] += best < 0
                        opt, p, holes = y.query(x)
                        stats['two'] += len(holes) == 2
                        need(size(opt) == best and len(holes) <= 2, (x, opt, p, holes, best))
                        if opt is not None:
                            need(opt in visible and visible[opt] <= target, 'returned graph')
                        if best < size(z):
                            need(any(all(q in visible[h] for h in family_az if size(h) > best)
                                     for q in holes), 'no single obstruction')
                        if n <= 3 or (d == 2 and s == size(z)+d and target == visible[a]):
                            proof, stats_tree = search(x)
                            need(size(proof[0]) == best and stats_tree['width'] <= s, 'search')
                            need(verify(x, proof) == (None if best < 0 else best), 'checker')
                            stats['tree_checks'] += 1
    return stats


def reject(x, fake):
    try:
        verify(x, fake)
    except ValueError:
        return 1
    raise ValueError('accepted invalid tree')


def negatives():
    x = Instance(6, 6, 0, 15, frozenset([3]), 0, 32767)
    p, _ = search(x)
    need(p[1][0] == 'split', 'root')
    bad = [[None, ['blocked']], [x.allowed, p[1]], [0, p[1]], [False, p[1]],
           [1 << 15, p[1]], [p[0], ['size']], [p[0], ['blocked']],
           [p[0], ['pack', [x.allowed] * 5]], [p[0], ['pack', [x.allowed]]],
           [p[0], ['pack', [0]]], [p[0], ['pack', []]],
           [p[0], ['split', 0, []]], [p[0], ['unknown']]]
    for i in (0, -1):
        q = deepcopy(p)
        del q[1][2][i]
        bad.append(q)
    return sum(reject(x, f) for f in bad)


def case(name, x, use_tree, use_poly):
    y = Profiles(x)
    optimum, pivot, holes = y.query(x)
    out = dict(name=name, n=x.n, t=x.t, d=x.d, s=x.s, target=sorted(x.target),
               installed=x.installed, allowed=x.allowed, optimum=optimum,
               capacity=size(optimum), crossing=pivot, holes=holes, cuts=y.cuts,
               transitions=y.joins, profiles=list(map(size, y.small_matching)),
               sparse=size(y.sparse[x.t-1]),
               edge_candidates=1 << size(x.allowed ^ x.installed))
    if use_poly:
        need(out['profiles'] == matching_sizes(x), 'polynomial disagreement')
        out['inclusion_exclusion'] = True
    if use_tree:
        proof, stats = search(x)
        need(size(proof[0]) == size(optimum), 'tree disagreement')
        need(verify(x, json.loads(json.dumps(proof))) == size(optimum), 'upper certificate')
        need(verify(x, [optimum, proof[1]]) == size(optimum), 'lower graph')
        out['tree'] = stats
        if name == 'six':
            out['proof'] = proof
    return out


def main():
    need(sys.argv[1:] in ([], ['--full']), 'pass --full or no arguments')
    full = bool(sys.argv[1:])
    cases = []
    for n, name in ((6, 'six'), (7, 'seven'), (10, 'ten'), (12, 'twelve')):
        m = n*(n-1)//2
        x = Instance(n, n, 0, m, frozenset([(n+1)//2]), 0, (1 << m)-1)
        row = case(name, x, n < 10, n < 10 or (full and n == 10))
        need(row['capacity'] == m - n + 1, 'complete case')
        cases.append(row)
    # Uneven masks, protected edges and nonconsecutive targets.
    z = sum(1 << i for i in range(28) if i % 3)
    for a, name in ((0, 'holes'), (2050, 'installed')):
        x = Instance(8, 6, 3, 18, frozenset([5, 8, 9, 10, 14]), a, z)
        cases.append(case(name, x, True, True))
    n = 10
    z = sum(1 << i for i in range(45) if i % 5 != 3)
    x = Instance(n, 7, 8, 12, frozenset([8, 10, 12]), 3, z)
    cases.append(case('matching', x, False, full))
    print(json.dumps(dict(cases=cases, rejected_mutations=negatives(),
                          small=[small(n, full) for n in (2, 3, 4)]),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
