"""Exact finite checks for barriers and the two kinds of stable intervals."""
import json
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stability import Graph, Stability, verify
from solver import Instance, Profiles


def need(test, why):
    if not test:
        raise ArithmeticError(why)


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def direct(n):
    """Vertex sets, and exact matching sizes by maximizing over edge subsets."""
    labels = range(n)
    pairs = list(combinations(labels, 2))
    graphs = range(1 << len(pairs))
    touched = [0] * len(graphs)
    size = [0] * len(graphs)
    for h in graphs:
        for i, (u, v) in enumerate(pairs):
            if h & (1 << i):
                touched[h] |= (1 << u) | (1 << v)
        if touched[h].bit_count() == 2*h.bit_count():
            size[h] = h.bit_count()
        else:
            size[h] = max(size[h ^ (1 << i)] for i in range(len(pairs)) if h >> i & 1)
    return pairs, [v.bit_count() for v in touched], size


def barrier_tests(n):
    """Compare peeling to an unrestricted minimum over all separators."""
    pairs, _, size = direct(n)
    counts = dict(n=n, graphs=len(size), positive_cut=0, all_singletons=0,
                  nonminimal_cut=0, maximum_gap=0, separators=0)
    # For each separator, cache component charges by the remaining edge mask.
    choices = []
    for cut in range(1 << n):
        internal = sum(1 << i for i, (u, v) in enumerate(pairs)
                       if not ((cut >> u | cut >> v) & 1))
        choices.append((cut.bit_count(), internal, {}))
    for h, k in enumerate(size):
        proof = Graph(n, h).proof()
        need(verify(n, h, h, proof) == k, 'matching disagreement')
        trial = []
        for cost, internal, cache in choices:
            part = h & internal
            if part not in cache:
                # Isolated vertices contribute zero. Merge equivalence classes.
                colors = list(range(n))
                for i, (u, v) in enumerate(pairs):
                    if part >> i & 1 and colors[u] != colors[v]:
                        colors = [colors[u] if w == colors[v] else w for w in colors]
                cache[part] = cost + sum(colors.count(w)//2 for w in set(colors))
            trial.append((cache[part], cost))
        best, fewest = min(trial)
        need(k == best, 'minimum charge disagreement')
        gap = proof[1].bit_count()-fewest
        need(gap >= 0, 'smaller separator')
        counts['separators'] += len(trial)
        counts['positive_cut'] += proof[1] != 0
        counts['all_singletons'] += all(b.bit_count() == 1 for b in proof[2])
        counts['nonminimal_cut'] += gap > 0
        counts['maximum_gap'] = max(gap, counts['maximum_gap'])
    return counts


def interval_tests(n, full):
    """Compare against all choices of both endpoints, using direct hit sets."""
    pairs, incident, size = direct(n)
    graphs = range(len(size))
    sub = [list(subsets(h)) for h in graphs]
    raw = {(t, d): [set(p.bit_count()+i for p in sub[h] for i in range(d+1)
                        if incident[p]+i >= t+d) for h in graphs]
           for t in range(2, n+1) for d in range(3)}
    schedules = [tuple(1 << i for i in range(len(pairs))),
                 tuple(i % 3 for i in range(len(pairs))),
                 tuple(1 << i for i in reversed(range(len(pairs))))]
    scores = {w: [sum(v for i, v in enumerate(w) if g >> i & 1) for g in graphs]
              for w in schedules}
    measures = dict(n=n, triples=0, weighted=0, weighted_narrower=0, possible_intervals=0, overlap_loss=0,
                    count_queries=0, tests=0, no_counts=0, fixed_size=0, saturated=0,
                    width_less=0, width_more=0, width_equal=0, switched_graphs=0)
    table = {(t, d, s): [frozenset(q for q in row if q <= s) for row in possible]
             for (t, d), possible in raw.items() for s in range(len(pairs)+d+2)}
    for z in graphs:
        for h in sub[z]:
            upper = [h | d for d in sub[z ^ h]]
            reference = Profiles(Instance(n, 2, 0, 0, frozenset(), h, z))
            best = reference.small_matching[size[h]]
            for e in sub[h]:
                if n == 4 and not full and e != 0:
                    continue
                obj = Stability(n, e, h, z)
                measures['triples'] += 1
                l, u, proof = obj.matching()
                need(verify(n, l, u, proof) == size[h], 'interval certificate')
                candidates = [(e | d, top, top.bit_count()-e.bit_count()-d.bit_count())
                              for d in sub[h ^ e] for top in upper]
                measures['possible_intervals'] += len(candidates)
                width = max(w for a, b, w in candidates if size[a] == size[b])
                need((l, u, width) in candidates and size[l] == size[u] and
                     best.bit_count() == u.bit_count(), 'matching width')
                measures['overlap_loss'] += (e & proof[0]).bit_count() < size[e]
                if full or n < 4 or (e == 0 and z == len(size)-1):
                    for weights in schedules:
                        a, b, certificate, score = obj.weighted(weights)
                        need(verify(n, a, b, certificate) == size[h], 'weighted proof')
                        weight = scores[weights]
                        greatest = max(weight[p ^ q] for p, q, _ in candidates
                                       if size[p] == size[q])
                        need((a, b, (a ^ b).bit_count()) in candidates and
                             greatest == score == weight[a ^ b], 'weighted interval')
                        measures['weighted'] += 1
                        measures['weighted_narrower'] += (a ^ b).bit_count() < width
                for t, d in raw:
                    if n == 4 and not full and (t, d) != (3, 1):
                        continue
                    caps = range(z.bit_count()+d+2) if full or n < 4 else (h.bit_count()+d,)
                    for s in caps:
                        visible = table[t, d, s]
                        a, b = obj.counts(t, d, s)
                        w = max(w for p, q, w in candidates if visible[p] == visible[q])
                        need((a, b, w) in candidates, 'source-count width')
                        for change in sub[b ^ a]:
                            need(visible[a | change] == visible[h], 'changed source counts')
                            measures['switched_graphs'] += 1
                        measures['count_queries'] += 1
                        measures['tests'] += len(candidates)
                        if not visible[h]:
                            measures['no_counts'] += 1
                        elif max(visible[h]) < s:
                            measures['fixed_size'] += 1
                            need(w == 0, 'unsaturated endpoint')
                        else:
                            measures['saturated'] += 1
                        measures['width_less'] += w < width
                        measures['width_equal'] += w == width
                        measures['width_more'] += w > width
    return measures


def examples(full):
    result = []
    for h, t, s in ((1, 2, 1), (7, 4, 3)):
        obj = Stability(4, 0, h, 63)
        low, high, proof = obj.matching()
        a, b = obj.counts(t, 0, s)
        result.append(dict(h=h, t=t, d=0, s=s, proof=proof, lower=low, upper=high,
                           match_width=(high ^ low).bit_count(), count_lower=a,
                           count_upper=b, count_width=(b ^ a).bit_count()))
    need([row['match_width'] for row in result] == [2, 2], 'star matching')
    need([row['count_width'] for row in result] == [5, 0], 'star contribution')
    paths = []
    for copies in range(1, 4 if full else 3):
        n = copies*4
        pairs = list(combinations(range(n), 2))
        h = sum(1 << pairs.index((i, i+1)) for i in range(n) if i % 4 != 3)
        e = sum(1 << pairs.index((i, i+1)) for i in range(n) if i % 4 == 1)
        low, high, proof = Stability(n, e, h, h).matching()
        need(low == high == h and not e & proof[0], 'path overlap')
        paths.append(dict(n=n, e=e, h=h, proof=proof))
    return result, paths


def corruptions():
    verify(4, 1, 7, [1, 1, [2, 4, 8]])
    bad = [[0, 1, [2, 4, 8]], [3, 1, [2, 4, 8]], [2, 1, [2, 4, 8]],
           [True, 1, [2, 4, 8]], [1, -1, [2, 4, 8]], [1, 1, [2, 4, 4]],
           [1, 1, [2, 4]], [1, 1, [2, 4, 8, 0]], [1, 1, [2, 4, 8, 16]],
           [1, 0, [3, 4, 8]], [1, 2, [1, 4, 8]], [1, 1, [6, 8]], [1, 1], None]
    tests = [(4, 1, 7, p) for p in bad]
    tests += [(4, 7, 7, [3, 3, [4, 8]]), (4, 1, 63, [1, 1, [2, 4, 8]]),
              (4, 1, 0, [1, 1, [2, 4, 8]]), (4, 0, 64, [0, 0, [1, 2, 4, 8]])]
    for args in tests:
        try:
            verify(*args)
        except ValueError:
            continue
        raise ArithmeticError('accepted corruption')
    return len(tests)


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--full']), 'option')
    full = bool(sys.argv[1:])
    stars, paths = examples(full)
    result = dict(stars=stars, paths=paths, rejected=corruptions(),
                  barriers=[barrier_tests(n) for n in range(7 if full else 6)],
                  intervals=[interval_tests(n, full) for n in range(2, 5)])
    print(json.dumps(result, sort_keys=True, indent=2))
