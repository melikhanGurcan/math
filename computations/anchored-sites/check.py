"""Exact small graph checks. Only integers and the Python standard library."""
import json
from functools import cache
from itertools import combinations, product
from math import comb


def need(condition, witness):
    if not condition:
        raise ValueError(witness)


def subsets(mask):
    original = mask
    yield mask
    while mask:
        mask = (mask - 1) & original
        yield mask


def spare(n, t, j):
    lim = max(t - 1, comb(t - 1, 2))
    if j == 0:
        return lim
    dense = comb(min(n, 2*j + 1), 2) if t <= 2*j+1 else 0
    return max(lim, dense, n - 1 + comb(2*j - 1, 2),
               j * (n-j) + comb(j, 2))


def order(n):
    ends = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    all_edges = (1 << len(ends)) - 1
    graphs = range(all_edges + 1)

    @cache
    def vertex_count(x):
        v = 0
        for i, e in enumerate(ends):
            if (x >> i) & 1:
                v |= e
        return v.bit_count()

    for x in graphs:
        need(set(subsets(x)) == {y for y in graphs if y | x == x}, x)
    sizes = [x.bit_count() for x in graphs]
    match = [max(sizes[y] for y in subsets(x) if vertex_count(y) == 2*sizes[y])
             for x in graphs]
    tests = dict(order=n, raw_profiles=0, original_masks=0, global_plans=0,
                 final_totals=0, reserve_totals=0, reserve_plans=0, old_blocked=0)
    for t in range(2, n+1):
        for d in range(4):
            b = t+d

            def start(x):
                return b - min(min(b, vertex_count(x))//2, match[x])

            @cache
            def formula(x, s):
                if vertex_count(x) < t:
                    return 0
                return sum(1 << q for q in range(start(x), min(s, sizes[x]+d)+1))

            @cache
            def raw(x, s):
                # Choose all sites used for pairs; choose singles from unused sites.
                out = 0
                for y in subsets(x):
                    for singles in range(min(d, s-sizes[y])+1):
                        if vertex_count(y)+singles >= b:
                            out |= 1 << (sizes[y]+singles)
                return out

            for x in graphs:
                for s in range(sizes[x], 2*len(ends)+1):
                    need(raw(x, s) == formula(x, s), (x, s, t, d))
                    tests['raw_profiles'] += 1

            @cache
            def families(e, w):
                return tuple(e | y for y in subsets(w ^ e))

            @cache
            def capacity(e, w, target, s):
                return max((sizes[y] for y in families(e, w)
                            if formula(y, s) & ~target == 0), default=-1)

            # Every labelled mask pair through n=3. For n=4 test all unrestricted
            # labelled pairs and all pairs with the second slot frozen.
            choices = [(x, x|y) for x in graphs for y in subsets(all_edges ^ x)]
            masks = (product(choices, repeat=2) if n < 4 else
                     (((x, all_edges), (y, w)) for x, y in product(graphs, repeat=2)
                      for w in sorted({y, all_edges})))
            for (x, u), (y, v) in masks:
                m = sizes[x] + sizes[y]
                target = raw(x, m) | raw(y, m)
                # The general criterion also allows an empty target.
                tests['original_masks'] += 1
                attainable = set()
                for i, j in product(families(x, u), families(y, v)):
                    s = sizes[i]+sizes[j]
                    if raw(i, s) | raw(j, s) == target:
                        attainable.add(s)
                    tests['global_plans'] += 1
                need(attainable == set(range(m, max(attainable)+1)), (x, y, u, v))
                for s in range(m, sizes[u]+sizes[v]+2):
                    a, c = capacity(x, u, target, s), capacity(y, v, target, s)
                    pred = min(a, c) >= 0 and s <= a+c
                    need(pred == (s in attainable), (t, d, s, x, y, u, v))
                    tests['final_totals'] += 1
                    tests['old_blocked'] += min(a, c) < 0
            for x in graphs:
                m = sizes[x]
                target = raw(x, m)
                if not target or target >> b:
                    continue
                # One installed graph, two previously empty slots.
                first = max(m+1, start(x)) if vertex_count(x) >= t and sizes[x]+d > m else None
                possible = set()
                for i, j in product(graphs, repeat=2):
                    s = m+sizes[i]+sizes[j]
                    if raw(x, s) | raw(i, s) | raw(j, s) == target:
                        possible.add(s)
                    tests['reserve_plans'] += 1
                for h in range(1, 2*len(ends)+2):
                    s = m+h
                    ok = (first is None or s < first) and h <= 2*spare(n, t, max(0, b-s-1))
                    need(ok == (s in possible), (x, s, t, d))
                    tests['reserve_totals'] += 1
            families.cache_clear()
            capacity.cache_clear()
            raw.cache_clear()
            formula.cache_clear()
    return tests


def main():
    data = [order(n) for n in (2, 3, 4)]
    totals = {k: sum(x[k] for x in data) for k in data[0] if k != 'order'}
    print(json.dumps(dict(cases=data, totals=totals), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
