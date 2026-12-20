"""Regenerate the signed-interval checks and the cardinality-price gap."""
from collections import Counter
from copy import deepcopy
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import issue, issue_range, signed_perfect
from corecheck import check, check_range, checked_signed
from switches import Direct, need, reference, rejected, subsets
from windows import Window


def survey(full):
    singles = Counter()
    ranges = Counter()

    def series(n, e, h, z, weights, direct, settings, rectangles):
        x = Window(n, e, h, z)
        lo = [e | f for f in subsets(h ^ e)]
        hi = [h | f for f in subsets(z ^ h)]
        cost = direct.weight

        def compare(rows, key, proof, value):
            below = [g for g in lo if all(row[g] & cap == row[h] & cap for row, cap in rows)]
            above = [g for g in hi if all(row[g] & cap == row[h] & cap for row, cap in rows)]
            l, u = proof[:2]
            need(l in below and u in above, 'direct admissibility')
            need(value == cost[u ^ l] == max(map(cost.get, above))-min(map(cost.get, below)),
                 'direct signed optimum')
            key['queries'] += 1
            key['mandatory'] += bool(e)
            key['negative_optional'] += any((z ^ e) >> i & 1 and w < 0
                                            for i, w in enumerate(weights))
            key['upper_records'] += len(proof[-1])
            key['branch_records'] += len(proof[4])
            for _, data in proof[4]:
                if data is None:
                    key['short'] += 1
                elif len(data) == 2:
                    key['failed'] += 1
                else:
                    key['priced'] += 1
                    key['positive_odd_cut'] += bool(data[2])

        for t, d, s in settings:
            args = (t, d, s, weights)
            proof = issue(x, *args)
            price = check(n, e, h, z, *args, proof)
            raw = direct.hits(t, d)
            mask = (1 << (s+1))-1
            compare([(raw, mask)], singles, proof, price)
            hits = raw[h] & mask
            if not hits:
                singles['empty'] += 1
            elif not hits >> s:
                singles['rigid'] += 1
            else:
                singles['capped'] += 1
                r = t+d-((hits & -hits).bit_length()-1)
                size = r+max(0, t-2*r)
                pins = e | sum(1 << i for i, w in enumerate(weights) if w < 0 and h >> i & 1)
                q = 0 if s-d <= pins.bit_count() else s-d
                count = comb(q, min(q, size))
                need(len(proof[4]) == count, 'branch count')
                singles['one_branch'] += count == 1
                singles['multiple_charged_labels'] += size-r > 1
        for b, p, q, low, high in rectangles:
            args = b, p, q, low, high, weights
            proof = issue_range(x, *args)
            score = check_range(n, e, h, z, *args, proof)
            rows = [(direct.hits(b-d, d), (1 << (s+1))-1)
                    for d in range(p, q+1) for s in range(low, high+1)]
            compare(rows, ranges, proof[2], score)
            ranges['settings'] += len(rows)
            ranges['narrow'] += proof[0] != z

    for n in range(2, 5):
        m = n*(n-1)//2
        for z in range(1 << m):
            patterns = product((-1, 0, 1), repeat=m) if full and n < 4 else [
                tuple((3*i+z) % 7-2 for i in range(m))]
            for values in patterns:
                direct = Direct(n, z, values)
                for h in subsets(z):
                    if not full and n == 4 and z != h:
                        continue
                    for e in subsets(h):
                        params = [(t, d, s) for t in range(2, n+1) for d in range(3)
                                  for s in range(z.bit_count()+d+2)]
                        if not full and n == 4:
                            params = [(t, d, s) for t, d, s in params
                                      if d == 1 and s in (2, h.bit_count()+1)]
                        boxes = [(b, b-n, b-2, 0, top) for b in (n, n+1)
                                 for top in sorted({b//2, (b+1)//2, b, z.bit_count()+b-1})]
                        series(n, e, h, z, values, direct, params, boxes)
    gen = Random(81553)
    for i in range(384 if full else 32):
        n = 5+i % 6
        m = n*(n-1)//2
        z = sum(1 << j for j in gen.sample(range(m), gen.randint(6, 9)))
        h = z if i % 2 else z & gen.randrange(1 << m)
        e = 0 if i % 3 else h & gen.randrange(1 << m)
        values = tuple(gen.randint(-2, 13) for _ in range(m))
        direct = Direct(n, z, values)
        params = [(t, 0, s) for t in (3, n) for s in range(2, h.bit_count()+2)]
        boxes = [(n, 0, n-2, 1, n//2+1), (n+1, 1, n-1, 2, h.bit_count()+2)]
        series(n, e, h, z, values, direct, params, boxes)
    return dict(singles), dict(ranges)


def matching(full):
    rng = Random(75023)
    cases = Counter()
    for index in range(2048 if full else 128):
        n = index % 15
        density = rng.randint(1, 8)
        bound = rng.choice((1, 7, 2**70))
        edges = [(i, j, rng.randint(-bound, bound)) for i, j in combinations(range(n), 2)
                 if rng.randrange(8) < density]
        proof = signed_perfect(n, edges)
        result = checked_signed(n, edges, proof)
        need(result == reference(n, edges), 'signed perfect matching')
        cases['graphs'] += 1
        cases['negative_edge'] += any(c < 0 for _, _, c in edges)
        if result is None:
            cases['failure'] += 1
        else:
            cases['finite'] += 1
            cases['negative_value'] += result < 0
            cases['positive_odd_cut'] += bool(proof[2])
    return dict(cases)


def examples():
    charges = (0, 0, 3, 3, 4, 0, 0, 0, 0, 6)
    window = Window(5, 3, 543, 543)
    direct = Direct(5, 543, charges)
    hits = direct.hits(5, 0)
    # Admissible means the incidence and matching thresholds are met,
    # without a total-size floor. Count three is the first possible hit.
    valid = [g | 3 for g in subsets(543 ^ 3) if hits[g | 3] >> 3 & 1]
    prices = []
    for s in (3, 4, 5):
        proof = issue(window, 5, 0, s, charges)
        score = check(5, 3, 543, 543, 5, 0, s, charges, proof)
        oracle = min(direct.weight[g] for g in valid if g.bit_count() >= s)
        need(direct.weight[543]-score == oracle, 'floor price')
        prices.append(oracle)
    half = min(direct.weight[g]+2*(4-g.bit_count()) for g in valid)
    need(prices == [6, 9, 10] and half == 8, 'scalar gap')
    example = issue(window, 5, 0, 4, charges)
    triple = (3, 0, 1, 7)
    quotas = (3, 0, 2, (-2, 1, 3))
    top = issue(Window(*triple), *quotas)
    need(check(*triple, *quotas, top) == 0, 'fixed negative')
    wide = (3, 0, 1, 0, 2, (2, 1, 3))
    narrow = issue_range(Window(*triple), *wide)
    need(check_range(*triple, *wide, narrow) == 0 and narrow[0] == 1, 'mask')

    broken = 0
    for change in range(14):
        bad = deepcopy(example)
        first = bad[4][0][1]
        if change == 0:
            bad[0] = 3
        elif change == 1:
            bad[0] = 543
        elif change == 2:
            bad[4].pop()
        elif change == 3:
            bad[4].append(bad[4][-1])
        elif change == 4:
            bad[4][0][0] = 0
        elif change == 5:
            first[1][0] -= 1
        elif change == 6:
            first[2][0][1] = -1
        elif change == 7:
            first[2][0][0] = 3
        elif change == 8:
            first[2].clear()
        elif change == 9:
            first[0][0] = first[0][1]
        elif change == 10:
            bad[3][0] = bad[3][1]
        elif change == 11:
            bad[4][0][1] = None
        elif change == 12:
            bad[2][1] = True
        else:
            bad[5][0].pop()
        broken += rejected(check, 5, 3, 543, 543, 5, 0, 4, charges, bad)
    for change in range(5):
        bad = deepcopy(top)
        if change == 0:
            bad[0] = 0
        elif change == 1:
            bad[-1].pop()
        elif change == 2:
            bad[-1].append(bad[-1][0])
        elif change == 3:
            bad[-1][0][0] = 7
        else:
            bad[-1][1][1][2].clear()
        broken += rejected(check, *triple, *quotas, bad)
    broken += rejected(check_range, *triple, *wide, [7]+narrow[1:])
    broken += rejected(issue, window, 5, 0, 4, (False,)+charges[1:])
    broken += rejected(checked_signed, 2, [(0, 1, -2)], [[[0, 1]], [0, 0], []])
    broken += rejected(signed_perfect, 2, [(0, 1, False)])
    return dict(floor_costs=prices, scalar_bound=half, proof=example, upper=top,
                restricted=narrow, rejected=broken)


def large(full):
    data = []
    for n in ((12, 24, 48, 96) if full else (12,)):
        m = n*(n-1)//2
        values = tuple(i % 13+1 for i in range(m))
        for shape, mask, total in [('star', (1 << (n-1))-1, n-1),
                                   ('complete', (1 << m)-1, n//2)]:
            window = Window(n, 0, mask, mask)
            proof = issue(window, n, 0, total, values)
            score = check(n, 0, mask, mask, n, 0, total, values, proof)
            need(len(proof[4]) == 1 and (shape != 'star' or score == 0), 'large')
            data.append(dict(n=n, shape=shape, free_value=score, branches=len(proof[4])))
    return data


def middle(full):
    totals = []
    for m in range(2, 13 if full else 7):
        n, j = 2*m, m//2
        pairs = list(combinations(range(n), 2))
        z = sum(1 << i for i, (a, b) in enumerate(pairs) if a % 2 == 0 and b == a+1)
        weights = (1,)*len(pairs)
        args = 2*j, 0, j, weights
        proof = issue(Window(n, 0, 0, z), *args)
        got = check(n, 0, 0, z, *args, proof)
        need(got == j-1 and len(proof[-1]) == comb(m, j), 'middle antichain')
        totals.append([m, got, len(proof[-1])])
    return totals


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--full']), 'option')
    full = bool(sys.argv[1:])
    output = {'examples': examples(), 'matching': matching(full), 'large': large(full)}
    output['middle'] = middle(full)
    output['single'], output['ranges'] = survey(full)
    print(json.dumps(output, indent=2, sort_keys=True))
