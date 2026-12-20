"""Replay all jumps and compare exact optima on synthetic inputs."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import json
import runpy

mod = runpy.run_path(str(Path(__file__).resolve().with_name("pivot.py")))
solve, base = mod["solve"], mod["base"]
need = base["need"]


def check_trace(rows, left, right, log, cert):
    # Independent expansion of ALL decreasing-clock restrictions at every step.
    last = 0
    earlier = set()
    previous = None
    for step, (pivot, size, start, stop, key) in enumerate(log):
        need(start == last and 0 < size)
        if pivot:
            i,j = pivot
            _,_,s,_ = rows[i]
            _,_,t,_ = rows[j]
            need(s < t and pivot not in earlier)
            A = [a-w*start for a,b,m,w in rows]
            B = [b+w*start for a,b,m,w in rows]
            events = {}
            for p,(_,_,u,_) in enumerate(rows):
                for q,(_,_,v,_) in enumerate(rows):
                    if u < v:
                        events[p,q] = Q(A[p]-B[q],v-u)
            need(left < events[i,j] == max(events.values()) <= right)
            need(not any(events[p] == events[i,j] for p in earlier))
            speed = Q(rows[i][3]+rows[j][3],t-s)
            if previous is not None:
                v,x,y = previous
                need(speed <= Q(x-events[i,j],start-v) < y)
            previous = start,events[i,j],speed
            earlier.add(pivot)
            batch = [("upper", k, i, j) for k,row in enumerate(rows) if row[2] < s]
            batch += [("lower", i, j, k) for k,row in enumerate(rows) if row[2] > t]
        else:
            need(step == 0)
            batch = [("edge", p, q) for p,q in product(range(len(rows)),repeat=2)]
        need(key in batch and size <= len(batch))
        d,t = base["line"](rows,left,right,key)
        if stop is None:
            need(step+1 == len(log) and cert[0] is None and d > 0 and t == 0)
            return
        need(size == len(batch) and t > 0 and stop == Q(d,t) > start)
        for test in batch:
            a,b = base["line"](rows,left,right,test)
            need(a <= b*stop)
        last = stop
    need(cert[0] == last)


def staircase(m):
    need(type(m) is int and m >= 1)
    U = m*m*3**m
    rows = [(0,0,0,0)]
    for j in range(1,m+1):
        b = 3**(m-j)
        rows.append((-(m+1)*U, -j*j*b, j, j*b))
    return rows+[(0,0,m+1,0)], -U, U


def run(full):
    summary = dict(cases=0, zero=0, positive=0, permanent=0, edge_batches=0,
                   pivot_batches=0, max_pivots=0, lower=0, upper=0)
    def check(rows, left, right):
        log = []
        ans = solve(rows,left,right,log)
        base["verify"](rows,left,right,ans)
        check_trace(rows,left,right,log,ans)
        need(ans[:3] == base["solve"](rows,left,right)[:3])
        need(ans[0] == base["eliminate"](rows,left,right))
        summary["cases"] += 1
        summary["permanent" if ans[0] is None else "positive" if ans[0] else "zero"] += 1
        k = sum(bool(x[0]) for x in log)
        summary["edge_batches"] += len(log)-k
        summary["pivot_batches"] += k
        summary["max_pivots"] = max(k,summary["max_pivots"])
        for entry in log:
            if entry[0]:
                summary[entry[-1][0]] += 1
    bank = [(a-h,a+h,s,w) for a,s,h,w in product((-2,2),(-1,0,1),(0,1),(0,1))]
    if not full:
        bank = [x for x in bank if x[3] == (x[1]-x[0])//2]
    for n in range(4):
        for rows in combinations_with_replacement(bank,n):
            for left,right in ((-2,2),(1,1)):
                check(rows,left,right)
    grid = summary["cases"]
    gen = Random(23687)
    more = 4096 if full else 128
    for _ in range(more):
        rows = [(gen.randrange(-9,7), gen.randrange(-6,10),
                 gen.randrange(-5,6),gen.randrange(4)) for _ in range(gen.randrange(2,10))]
        check(rows,gen.randrange(-4,1),gen.randrange(5))
    steps = []
    for m in list(range(1,9))+([12,16,32,64] if full else []):
        args = staircase(m)
        log = []
        cert = solve(*args,log)
        base["verify"](*args,cert)
        check_trace(*args,log,cert)
        need(cert[:3] == (m,0,0))
        need([x[:4] for x in log] == [((0,j),m+1-j,j-1,j) for j in range(1,m+1)])
        steps.append([m,len(log),sum(x[1] for x in log)])
    log = []
    args = staircase(4)
    cert = solve(*args,log)
    rejected = 0
    for mutated in (log[1:],log[:-1],log[::-1],log+[log[0]],
                    [((),)+log[0][1:]]+log[1:],
                    [log[0][:3]+(Q(1,2),log[0][4])]+log[1:]):
        try:
            check_trace(*args, mutated,cert)
        except ValueError:
            rejected += 1
    need(rejected == 6)
    return dict(grid=grid, seeded=more, results=summary, staircase=steps, rejected=rejected)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    print(json.dumps(run(p.parse_args().full),indent=2))
