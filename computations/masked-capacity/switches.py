"""Reproduce the certificates and weighted interval checks in Sections 16–20."""
from collections import Counter
from copy import deepcopy
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blossom import perfect
from dual import verify
from stability import Stability
from switchproof import check
from windows import Window


def need(test, reason):
    if not test:
        raise ArithmeticError(reason)


def subsets(g):
    p = g
    while True:
        yield p
        if not p:
            return
        p = (p-1) & g


def reference(n, edges):
    """Small perfect matching by splitting at the first remaining vertex."""
    links = [[] for _ in range(n)]
    for i, j, price in edges:
        links[i].append((1 << j, price))

    @cache
    def rec(r):
        if not r:
            return 0
        bit = r & -r
        choices = []
        for other, price in links[bit.bit_length()-1]:
            if r & other:
                tail = rec(r ^ bit ^ other)
                if tail is not None:
                    choices.append(price+tail)
        return min(choices, default=None)

    answer = rec((1 << n)-1)
    rec.cache_clear()
    return answer


def matchings(full):
    counts = Counter()
    gen = Random(126177)

    def run(n, edges):
        report = {}
        proof = perfect(n, edges, report)
        value = verify(n, edges, proof)
        need(value == reference(n, edges), 'matching price')
        counts['graphs'] += 1
        counts['failure' if value is None else 'perfect'] += 1
        if value is not None:
            counts['positive_odd_dual'] += bool(proof[2])
        counts.update(report)

    n = 6 if full else 4
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        run(n, [(a, b, ((i+3)*(mask+1)) % 7) for i, (a, b) in enumerate(pairs)
                if mask >> i & 1])
    for i in range(1024 if full else 128):
        n = i % (17 if full else 11)
        density, top = gen.randint(1, 8), gen.choice([1, 2, 3, 7, 64])
        edges = [(a, b, gen.randrange(top)) for a, b in combinations(range(n), 2)
                 if gen.randrange(8) < density]
        gen.shuffle(edges)
        run(n, edges)
    return dict(counts)


class Direct:
    """Every set of paired sites and every possible number of single hits."""
    def __init__(self, n, z, weights):
        self.z = z
        pairs = list(combinations(range(n), 2))
        self.incident = {}
        self.weight = {}
        for g in subsets(z):
            self.incident[g] = len({v for i, edge in enumerate(pairs)
                                    if g >> i & 1 for v in edge})
            self.weight[g] = sum(w for i, w in enumerate(weights) if g >> i & 1)
        self.tables = {}

    def hits(self, t, d):
        if (t, d) not in self.tables:
            possible = {}
            for g in self.incident:
                counts = 0
                for p in subsets(g):
                    for single in range(d+1):
                        if self.incident[p]+single >= t+d:
                            counts |= 1 << (p.bit_count()+single)
                possible[g] = counts
            self.tables[t, d] = possible
        return self.tables[t, d]


def cases(full):
    totals = {key: Counter() for key in ('small', 'five', 'sparse')}

    def series(key, n, e, h, z, weights, direct, parameters):
        result = totals[key]
        result['centers'] += 1
        solver = Window(n, e, h, z)
        old = Stability(n, e, h, z) if key == 'small' else None
        down = [e | p for p in subsets(h ^ e)]
        up = [h | p for p in subsets(z ^ h)]
        for t, d, s in parameters:
            result['queries'] += 1
            raw = direct.hits(t, d)
            cap = (1 << (s+1))-1
            desired = raw[h] & cap
            low = [p for p in down if raw[p] & cap == desired]
            high = [p for p in up if raw[p] & cap == desired]
            proof = solver.issue(t, d, s)
            width = check(n, e, h, z, t, d, s, proof)
            lo, hi = proof[:2]
            need(lo in low and hi in high, 'endpoint mismatch')
            best = max(map(int.bit_count, high))-min(map(int.bit_count, low))
            need(width == best, 'width')
            if old is not None:
                a, b = old.counts(t, d, s)
                need((b ^ a).bit_count() == best, 'support recurrence')
            if not desired:
                result['empty'] += 1
            elif desired >> s:
                result['hits_cap'] += 1
                r = t+d-((desired & -desired).bit_length()-1)
                need(solver.overlap(r, t) == solver.lower(r, t)[0].bit_count(),
                     'secondary price')
            else:
                result['rigid'] += 1
                need(lo == hi == h, 'missed rigidity')
            result['nonempty_prefix'] += bool(proof[5])
            result['free_edges'] += width
            # The five-label family covers all central graphs. Use one quota
            # per graph for the more expensive weighted recurrence.
            if key == 'five' and (t, d) != (5, 0):
                continue
            a, b, score = solver.weighted(t, d, s, weights)
            weight = direct.weight
            need(a in low and b in high and score == weight[b ^ a], 'weighted endpoints')
            optimum = max(map(weight.get, high))-min(map(weight.get, low))
            need(optimum == score, 'free weight')
            result['weighted'] += 1
            if weight[hi ^ lo] < optimum:
                result['cardinality_choice_loses_weight'] += 1
            if (a ^ b).bit_count() < width:
                result['weighted_choice_frees_fewer'] += 1

    for n in range(2, 5 if full else 4):
        m = n*(n-1)//2
        for z in range(1 << m):
            weights = tuple((7*i+z) % 11 for i in range(m))
            direct = Direct(n, z, weights)
            for h in subsets(z):
                for e in subsets(h):
                    parameters = ((t, d, s) for t in range(2, n+1) for d in range(3)
                                  for s in range(z.bit_count()+d+2))
                    series('small', n, e, h, z, weights, direct, parameters)
    n, z = 5, 1023
    weights = (1, 9, 0, 3, 7, 2, 3, 8, 4, 6)
    direct = Direct(n, z, weights)
    for h in range(0, z+1, 1 if full else 97):
        qs = ((t, d, (t+d+1)//2) for t in range(2, 6) for d in range(3))
        series('five', n, 0, h, z, weights, direct, qs)

    gen = Random(27769)
    for i in range(512 if full else 16):
        n = 5 + i % 6
        m = n*(n-1)//2
        z = sum(1 << j for j in gen.sample(range(m), gen.randint(5, 9)))
        h = z & gen.getrandbits(m)
        e = h & gen.getrandbits(m)
        weights = tuple(gen.randint(0, 18) for _ in range(m))
        qs = [(gen.randint(2, n), gen.randint(0, 4), gen.randint(0, 11))
              for _ in range(4)]
        series('sparse', n, e, h, z, weights, Direct(n, z, weights), qs)
    return {k: dict(v) for k, v in totals.items()}


def structured(full):
    data = []
    for n in ([6, 12, 24, 48, 96] if full else [6, 12]):
        cycle = sum(1 << i for i, (a, b) in enumerate(combinations(range(n), 2))
                    if b == a+1 or (a == 0 and b == n-1))
        star = (1 << (n-1))-1
        complete = (1 << (n*(n-1)//2))-1
        for name, h, s, goal in [('star', star, n-1, 0),
                                 ('cycle', cycle, n//2, complete.bit_count()-n//2)]:
            z = star if name == 'star' and n > 24 else complete
            proof = Window(n, 0, h, z).issue(n, 0, s)
            width = check(n, 0, h, z, n, 0, s, proof)
            need(width == goal, 'structured example')
            data.append(dict(n=n, graph=name, complete=z == complete, width=width,
                             dummy=n-2*len(proof[2][0]), records=len(proof[5])))
    return data


def examples():
    data = []
    for n, e, h, z, t, d, s in [(4, 0, 7, 63, 4, 0, 3), (5, 48, 58, 58, 5, 0, 3),
                                (4, 16, 30, 30, 2, 2, 2)]:
        proof = json.loads(json.dumps(Window(n, e, h, z).issue(t, d, s)))
        width = check(n, e, h, z, t, d, s, proof)
        data.append(dict(inputs=[n, e, h, z, t, d, s], proof=proof, width=width))
    need([row['width'] for row in data] == [0, 1, 2], 'examples')
    weighted = Window(4, 16, 30, 30).weighted(2, 2, 2, (10, 10, 1, 1, 1, 10))
    need(weighted == (28, 30, 10), 'strict weight contrast')
    data[-1]['weighted'] = list(weighted)
    return data


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise ArithmeticError('accepted corruption')


def negatives(star):
    triangle = [(i, j, 0) for i, j in combinations(range(6), 2) if i//3 == j//3]
    bridge = triangle+[(2, 3, 1)]
    proof = perfect(6, bridge)
    failure = perfect(6, triangle)
    need(verify(6, bridge, proof) == 1 and proof[2], 'odd price')
    need(verify(6, triangle, failure) is None, 'odd obstruction')
    bad = [failure, [proof[0], [0]*6, []], [proof[0], [True]*6, proof[2]],
           [proof[0], proof[1], [[3, 2]]], [proof[0], proof[1], [[7, -1]]],
           [proof[0], proof[1], [[7, 5]]], [proof[0][:1]*3, proof[1], proof[2]],
           [0, [7, 7]], [True, [7, 56]], [0, []], [1, [2]]]
    count = sum(rejected(verify, 6, bridge, p) for p in bad)
    for malformed in [[(0, 1, -1)], [(0, 2, 1)], [(0, 1, True)], [(0, 1, 0)]*2]:
        count += rejected(perfect, 2, malformed)
    proof = star['proof']
    need(proof[5], 'missing prefix')
    for index, item in enumerate([1, 63, None, None, [], []]):
        bad = deepcopy(proof)
        bad[index] = item
        count += rejected(check, *star['inputs'], bad)
    bad = deepcopy(proof)
    bad[3][1][0] += 1
    count += rejected(check, *star['inputs'], bad)
    count += rejected(check, *star['inputs'][:-1], -1, proof)
    count += rejected(Window(4, 0, 7, 63).weighted, 4, 0, 3, (1,)*5+(-1,))
    return dict(rejected=count, bridge=perfect(6, bridge), disconnected=failure)


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--full']), 'option')
    full = bool(sys.argv[1:])
    demos = examples()
    result = dict(examples=demos, negatives=negatives(demos[0]),
                  matchings=matchings(full), structured=structured(full), tests=cases(full))
    print(json.dumps(result, sort_keys=True, indent=2))
