"""Enumerate the strict subsets using the original matrix and a second solver."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import runpy

here = Path(__file__).resolve().parent
base = runpy.run_path(str(here.parent / 'check.py'))
ep = runpy.run_path(str(here / 'check_endpoints.py'))
report = json.loads((here / 'endpoints.json').read_bytes())
need, solve = base['need'], base['solve']
dot = base['dot']


def enumerate_proper(record):
    t = Q(record['t'])
    M, b, w = base['rows']([0, 0, t, 0, 0, t, 0])
    need(all((tuple(m), d, q) == r[:3] for m, d, q, r in
             zip(M, b, w, ep['rows'](t), strict=True)), 'inconsistent systems')
    x = list(map(Q, record['primal']))
    R = Q(report['threshold'])
    slacks = [y + R*q - dot(m, x) for m,y,q in zip(M,b,w,strict=True)]
    active = [i for i,s in enumerate(slacks) if s == 0]
    need(min(slacks) == 0 and active == record['active'], 'incorrect active set')
    matches, tested = [], 0
    for n in range(1, len(active)):
        for I in combinations(active, n):
            tested += 1
            A = list(zip(*(M[i] + [w[i]] for i in I)))
            try:
                u, ker, _ = solve(A, [0]*6+[1])
            except ValueError as err:
                if str(err) != 'inconsistent system':
                    raise
                continue
            need(not ker, 'proper support has an unexpected free direction')
            if min(u) > 0:
                need(-dot(u, [b[i] for i in I]) == R, 'wrong dual objective')
                matches.append(list(I))
    need(sorted(matches) == sorted(v['support'] for v in record['dual_vertices']),
         'unlisted support or spurious vertex')
    need(tested == 254 and min(map(len, matches)) == 6, 'minimum support')
    return dict(t=str(t), subsets=tested, proper_supports=matches)


def negative_tests():
    low, high, check = ep['LOW'], ep['HIGH'], ep['endpoint']
    wrong = [(ep['LEFT']-1, low, 43, Q(-1,43)),
             (ep['RIGHT']+1, high, 18, Q(1,18)),
             (ep['LEFT'], {**low,0:5}, 43, Q(-1,43)),
             (ep['RIGHT'], high, 17, Q(1,18)),
             (ep['LEFT'], low, 43, Q(1,43))]
    for args in wrong:
        try:
            check(*args)
        except ValueError:
            continue
        raise ValueError('accepted a deliberately corrupted witness')
    return len(wrong)


if __name__ == '__main__':
    print(json.dumps(dict(supports=[enumerate_proper(r) for r in report['endpoints']],
                          rejected_mutations=negative_tests()), indent=2))
