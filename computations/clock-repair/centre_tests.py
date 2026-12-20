"""Exact tests for the middle-slope solver. Run with --full for all cases."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import json
import runpy

here = Path(__file__).resolve().parent
alg = runpy.run_path(str(here / "centres.py"))
prior = runpy.run_path(str(here / "batches.py"))
base = alg["base"]
need = base["need"]


def all_ratios(sides):
    """Strict excess set of the normalized lines over the whole real axis."""
    result = None
    for (h, v, _), (k, t, _) in product(*sides):
        if not v+t:
            if h+k > 0:
                return "permanent"
        else:
            val = Q(h+k, v+t)
            if result is None or val > result:
                result = val
    return result


def replay(rows, left, right, cert, trace):
    """Enumerate scalar comparisons explicitly and check every batch."""
    base["verify"](rows, left, right, cert)
    slopes = sorted({row[2] for row in rows})
    groups = {None: []}
    for key in base["keys"](rows):
        if key[0] == "zero":
            continue
        mid = None if key[0] == "edge" else rows[key[2]][2]
        groups.setdefault(mid, []).append(key)
    used = set()
    radius = 0
    for index, (mid, old, new, key) in enumerate(trace):
        need(old == radius and old is not None and key in groups[mid])
        if mid is None:
            need(index == 0)
        else:
            need(mid in slopes[1:-1] and mid not in used)
            used.add(mid)
        d, t = base["line"](rows, left, right, key)
        if new is None:
            need(t == 0 and d > 0 and index+1 == len(trace))
        else:
            need(old < new and t > 0 and new*t == d)
            for cut in groups[mid]:
                a, b = base["line"](rows, left, right, cut)
                need(a <= new*b)
        radius = new
    need(radius == cert[0] and len(used) <= max(0, len(slopes)-2))


def main(full):
    pruning = dict(rounds=0, discarded=0, parallel_only=0, left=0, right=0)
    def audit(before, after, test, right):
        need(all_ratios(before) == all_ratios(after))
        need(all(set(y) <= set(x) for x, y in zip(before, after, strict=True)))
        pruning["rounds"] += 1
        pruning["discarded"] += sum(map(len, before))-sum(map(len, after))
        pruning["parallel_only" if test is None else "right" if right else "left"] += 1

    def check(rows, left, right, counts, use_audit=True):
        trace = []
        answer = alg["solve"](rows, left, right, trace, audit if use_audit else None)
        replay(rows, left, right, answer, trace)
        need(answer[:3] == base["solve"](rows, left, right)[:3])
        need(answer[0] == base["eliminate"](rows, left, right))
        old = []
        need(answer[:3] == prior["solve"](rows, left, right, old)[:3])
        middle = [c for c in trace if c[0] is not None]
        n, k = len(middle), sum(bool(t[0]) for t in old)
        counts["cases"] += 1
        counts["permanent" if answer[0] is None else "positive" if answer[0] else "zero"] += 1
        counts["edge"] += len(trace)-n
        counts["middle"] += n
        counts["pivot"] += k
        counts["max_middle"] = max(counts["max_middle"], n)
        counts["fewer" if n<k else "more" if n>k else "same"] += 1
        counts["duplicate_slope"] += sum(
            sum(u == mid for _, _, u, _ in rows)>1 for mid, *_ in middle)
        return answer, trace

    def fresh():
        return dict(cases=0, permanent=0, positive=0, zero=0, edge=0, middle=0,
                    pivot=0, max_middle=0, fewer=0, same=0, more=0, duplicate_slope=0)

    common = fresh()
    bank = [(c-h,c+h,s,w) for c,s,h,w in product((-2,2),(-1,0,1),(0,1),(0,1))]
    if not full:
        bank = [x for x in bank if x[3] == (x[1]-x[0])//2]
    for n in range(4):
        for rows in combinations_with_replacement(bank, n):
            for left,right in ((-2,2),(1,1)):
                check(rows,left,right,common)
    grid = common["cases"]
    rng = Random(23687)
    more = 4096 if full else 128
    for _ in range(more):
        n = rng.randrange(2,10)
        rows = [(rng.randrange(-9,7), rng.randrange(-6,10),
                 rng.randrange(-5,6),rng.randrange(4)) for _ in range(n)]
        check(rows,rng.randrange(-4,1),rng.randrange(5),common)

    # Repeated middle slopes, rational inputs and narrow anchored windows.
    extra = fresh()
    rng = Random(29417)
    for z in range(600 if full else 56):
        k = 3+z%6
        rows = [(0,0,0,0), (0,0,k,0)]
        for j in range(1,k):
            for _ in range(1+int(j == (z%(k-1))+1)):
                c = Q(rng.randint(-12,12),rng.randint(1,4))
                h = Q(rng.randint(0,4),rng.randint(1,5))
                w = Q(rng.randint(0,7),rng.randint(1,4))
                rows.append((c-h,c+h,j,w))
        rng.shuffle(rows)
        check(rows,-20,20,extra)

    stairs = []
    for m in list(range(1,9))+([12,16,32,64] if full else []):
        rows, left, right = prior["staircase"](m)
        log = []
        coeff = alg["solve"](rows,left,right,log)
        replay(rows,left,right,coeff,log)
        need(coeff[:3] == base["solve"](rows,left,right)[:3] == (m,0,0))
        need([x[:3] for x in log] == [(j,j-1,j) for j in range(1,m+1)])
        stairs.append([m,len(log)])

    # Independently force longer partition lists and simultaneous crossings.
    rng = Random(8067)
    lists = 0
    for n in [26,27,53,101]+([257,513] if full else []):
        for scale in [1,3,1000000]:
            items = [Q(rng.randrange(-scale,scale+1),1+i%5) for i in range(n)]
            order = sorted(items)
            for k in [0,1,n//2,n-2,n-1]:
                need(alg["select"](items,k) == order[k])
                lists += 1
        # One side is a singleton. The entire other side ties at radius 1.
        sides = [[(Q(0),Q(0),0)], [(Q(j),Q(j),j) for j in range(1,n+1)]]
        i,j = alg["prune"](sides,audit)
        need((i[0]+j[0]) == (i[1]+j[1]) > 0)

    args = prior["staircase"](4)
    trail = []
    cert = alg["solve"](*args,trail)
    rejected = 0
    a,b,c,d = trail[0]
    for bad in [trail[:-1],trail[::-1],trail+trail,[(a+1,b,c,d)]+trail[1:],
                [(a,b,c+1,d)]+trail[1:],[(a,b,None,d)]]:
        try:
            replay(*args,cert,bad)
        except (ValueError,KeyError):
            rejected += 1
    need(rejected == 6)
    return dict(grid=grid,seeded=more,common=common,additional=extra,staircase=stairs,
                pruning=pruning,selection=lists,rejected=rejected)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    print(json.dumps(main(cli.parse_args().full),indent=2))
