"""Compare growth over multiple site additions with graph enumeration."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
from math import comb
from pathlib import Path
import runpy


def require(condition, context):
    if not condition:
        raise ValueError(context)


def u(n, t, j):
    permanent = max(t-1, comb(t-1, 2))
    if j <= 0:
        return permanent
    return max(permanent, n-1+comb(2*j-1, 2), j*n-comb(j+1, 2),
               comb(min(n, 2*j+1), 2) if t <= 2*j+1 else 0)


@lru_cache(None)
def joint(n, t, a, h):
    cap = a*u(n, t, t//2)
    return max(1 + (cap+h-y-1)//u(n, t, t-y-h-1) + 1
               for y in range((t+1)//2, t))


def experiment(src, n):
    curves = {src['coverage'](graph) for graph in src['graphs'](n)}
    q = 3 if n == 3 else n-1
    cases = Counter()
    steps = (1, 2, 3, 4, 8, 13)
    limit = 56
    full = {}
    for t in range(2, n+1):
        best = Counter()
        mask = (1 << t) - (1 << ((t+1)//2))
        for d in range(limit-t+1):
            # h in the graph procedure is bounded by n-t. Beyond that
            # point only the clipping at the total site count changes.
            if d <= n-t:
                dp = src['collections'](curves, t, d, limit)
            rows = [{} for _ in dp]
            for M in range(d+(t+1)//2, limit+1):
                for key, groups in dp[M].items():
                    clipped = key & ((1 << (1+min(t,M-d)))-1)
                    if clipped == 0 or clipped & ~mask:
                        continue
                    rows[M][clipped] = min(rows[M].get(clipped, limit+1), groups)
            for M, row in enumerate(rows):
                for target, a in row.items():
                    for h in steps:
                        if M+h > limit:
                            continue
                        b = rows[M+h][target]
                        top = joint(n,t,a,h)
                        ctx = (n,t,d,M,target,a,h,b,top)
                        require(b <= top <= a*q+h, ctx)
                        require((b == a*q+h) == (t == 2 and M == a*q), ctx)
                        cases['comparisons'] += 1
                        cases['equality'] += int(b == a*q+h)
                        if t >= 3:
                            P = max(t-1, comb(t-1, 2))
                            require(b <= a*(n-1)+(h+P-2)//P, ctx)
                        best[a,h] = max(best[a,h], b)
        for (a,h), observed in best.items():
            # The whole witness, including D = a*H-y, must fit in the grid.
            bound = a*u(n,t,t//2)
            if bound+max(h, t-t//2) <= limit:
                require(observed == joint(n,t,a,h), (n,t,a,h,observed))
                full[t,a,h] = observed
    return dict(n=n, **cases, maxima_in_grid=len(full),
                attained_totals=sum(full.values()))


if __name__ == '__main__':
    source = Path(__file__).resolve().parents[1]/'group-counts'/'check.py'
    require(hashlib.sha256(source.read_bytes()).hexdigest() ==
            '50ddaee5d0996e0f7372c54005cf02a7f33785a1d8af03595037800c01b2938e',
            'unexpected graph source')
    src = runpy.run_path(str(source))
    rows = [experiment(src,n) for n in range(2,8)]
    print(json.dumps(dict(rows=rows, total=sum(x['comparisons'] for x in rows),
                          exact_maxima=sum(x['maxima_in_grid'] for x in rows)),
                     sort_keys=True, indent=2))
