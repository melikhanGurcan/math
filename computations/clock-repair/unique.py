"""Distinct slopes, exact route checks and an explicit integer work model."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

old = run_path(str(Path(__file__).with_name("routes.py")))
lib, base, need, rules = (old[x] for x in ("lib", "base", "need", "rules"))


def rows_for(m):
    """Scale all intercepts, expansion rates and the clock box by mH."""
    need(type(m) is int and m >= 6)
    h = m*m*3**m
    b, scale = 3**(m-4), m*h
    v = (m-3)*9*b
    rows = [(0,0,-2*h,0), (0,0,0,0), (0,0,2*h,0),
            (54*b,h,h,27*b), (-h,0,h+1,Q(27*b*(1+h),h)),
            (18*b,h,-2*h-1,9*b), (m*v,h,-2*h+1,v),
            (27*b,h,-3,9*b), (15*b,h,1,3*b),
            (4*b,h,-h,Q(4*b,m)), (-h,0,1-h,Q((m-4)*b*(h+1),scale))]
    rows.extend((j*j*3**(m-j),h,-j,j*3**(m-j)) for j in range(5,m+1))
    need(all((scale*w) % 1 == 0 for _,_,_,w in rows))
    return [(scale*a,scale*d,s,int(scale*w)) for a,d,s,w in rows], scale*h


def seven():
    return [(117,142,32,16), (233,335,138,177), (1,76,260,12), (-68,-27,261,39),
            (-80,-22,379,7), (-502,-250,434,173), (-24,219,437,3)], 1000


def old_trials(full):
    """Split both duplicated slopes in the earlier ten-row system."""
    rows, box = old["compact"]()
    tally = Counter()
    steps = (-3,-2,-1,1,2,3)
    scales = (8,16,32,64,128,256,512,1024) if full else (8,)
    for h,i,j,x,y in product(scales,(3,4),(7,9),steps,steps):
        data = [(a,b,h*s+(x if k==i else y if k==j else 0),w)
                for k,(a,b,s,w) in enumerate(rows)]
        need(len({r[2] for r in data}) == len(rows))
        optimum = base["eliminate"](data,-box,box)
        lengths = []
        for rule in rules:
            trace = []
            answer = lib["solve"](rule,data,-box,box,trace)
            base["verify"](data,-box,box,answer)
            need(answer[0] == optimum)
            lengths.append(len(trace))
        tally[tuple(lengths)] += 1
    need(tally == {(3,3,3): 144*len(scales)})
    return [[counts, freq] for counts, freq in sorted(tally.items())]


def width(z):
    return max(1, z.bit_length())


class Bill:
    """A signed-magnitude proxy. Each addition or comparison reserves one carry bit."""
    def __init__(self):
        self.total = 0

    def add(self, x, y):
        self.total += 1+max(width(x),width(y))
        return x+y

    def mul(self, x, y):
        self.total += width(x)*width(y)
        return x*y

    def cmp(self, x, y):
        self.total += 1+max(width(x),width(y))
        return (x > y)-(x < y)

    def ratio(self, x, y):
        return self.cmp(self.mul(x[0],y[1]), self.mul(x[1],y[0]))


def setup(rows, box):
    """Insertion-sort the supplied order, then check every endpoint at zero."""
    b = Bill()
    order = []
    for i, row in enumerate(rows):
        j = len(order)
        while j and b.cmp(rows[order[j-1]][2],row[2]) > 0:
            j -= 1
        order.insert(j,i)
    sorting = b.total
    need(all(rows[i][2] < rows[j][2] for i,j in zip(order,order[1:])))
    for i,j in product(order,repeat=2):
        a,_,s,_ = rows[i]
        _,d,t,_ = rows[j]
        end = box if b.cmp(s,t) < 0 else -box
        need(b.cmp(b.add(b.add(a,-d), b.mul(b.add(s,-t),end)),0) <= 0)
    return order, sorting, b.total-sorting


def highest(rows,order,r,b):
    top, winners = None, []
    for i,j in combinations(order,2):
        a,_,s,w = rows[i]
        _,d,t,v = rows[j]
        x = (b.add(b.mul(b.add(a,-d),r[1]),-b.mul(b.add(w,v),r[0])),
             b.mul(b.add(t,-s),r[1]))
        cmp = 1 if top is None else b.ratio(x,top)
        if cmp > 0:
            top, winners = x, [(i,j)]
        elif cmp == 0:
            winners.append((i,j))
    return top, winners


def scalar(rows,key,b):
    kind,i,j,k = key
    a,h,s,w = rows[i]
    c,d,t,v = rows[j]
    e,f,u,z = rows[k]
    l,r,g = b.add(t,-s),b.add(u,-t),b.add(u,-s)
    den = b.add(b.add(b.mul(r,w),b.mul(g,v)),b.mul(l,z))
    if kind == "upper":
        num = b.add(b.add(b.mul(g,c),-b.mul(r,h)),-b.mul(l,f))
    else:
        num = b.add(b.add(b.mul(r,a),b.mul(l,e)),-b.mul(g,d))
    return num,den


def replay(rows,box,order,rule,trace):
    """Full lists, unreduced ratios and a fresh scan after every update."""
    slopes = [row[2] for row in rows]
    b = Bill()
    r = (0,1)
    moves = []
    for step in [*trace,None]:
        start = b.total
        clock, pivots = highest(rows,order,r,b)
        need(b.ratio((-box,1),clock) <= 0 and b.ratio(clock,(box,1)) <= 0)
        p,q = pivots[0]
        left = [("upper",i,p,q) for i in order if slopes[i] < slopes[p]]
        right = [("lower",p,q,k) for k in order if slopes[k] > slopes[q]]
        tests = left+right
        values = [scalar(rows,k,b) for k in tests]
        failed = [b.ratio(x,r)>0 for x in values]
        if step is None:
            need(not any(failed))
            return moves, b.total-start
        need(len(pivots)==1 and any(failed))
        mid = p if any(failed[:len(left)]) else q
        best = r
        ties = []
        candidates = [] if rule=="group" else list(zip(tests,values))
        if rule != "pair":
            lo = [i for i in order if slopes[i]<slopes[mid]]
            hi = [k for k in order if slopes[k]>slopes[mid]]
            for i,k,kind in product(lo,hi,("upper","lower")):
                key = (kind,i,mid,k)
                candidates.append((key,scalar(rows,key,b)))
        for key,x in candidates:
            cmp = b.ratio(x,best)
            if cmp > 0:
                need(x[1] > 0)
                best, ties = x, [key]
            elif cmp == 0 and x[1]>0:
                ties.append(key)
        need(Q(*best)>Q(*r) and (slopes[mid],(p,q),Q(*best))==step[:3])
        need(step[3] in ties)
        moves.append(dict(radius=str(Q(*r)),clock=str(Q(*clock)),pivot=[p,q],
                          middle=mid,target=str(Q(*best)),attainers=sorted(set(ties)),
                          charge=b.total-start))
        r = best
    raise ValueError("missing final scan")


def case(rows,box,expected,details=False):
    order,sort,init = setup(rows,box)
    need(len(order)==len(rows))
    sorted_order,_,sorted_init = setup([rows[i] for i in order],box)
    need(sorted_order==list(range(len(rows))) and sorted_init==init)
    counts, costs, finals, details_by_rule = [],[],[],{}
    optimum = base["eliminate"](rows,-box,box) if len(rows) <= 19 else None
    for rule,target in zip(rules,expected):
        trace = []
        answer = lib["solve"](rule,rows,-box,box,trace)
        base["verify"](rows,-box,box,answer)
        if optimum is None:
            optimum = answer[0]
        need(answer[0]==optimum)
        if type(target) is int:
            need(len(trace)==target)
        else:
            need([x[2] for x in trace]==target)
        moves,final = replay(rows,box,order,rule,trace)
        counts.append(len(moves))
        finals.append(final)
        costs.append(sum(x["charge"] for x in moves)+final)
        if details:
            details_by_rule[rule] = moves
    need(counts[2]>max(counts[:2]))
    slices = [(w+63)//64 for w in costs]
    out = dict(rows=len(rows),optimum=str(optimum),updates=counts,
               input_max_bits=max(width(x) for row in rows for x in row),
               insertion_sort=sort,endpoints=init,final_scans=finals,work=costs,
               turns_64=min(2*slices[0]-1,2*slices[1]))
    if details:
        out.update(input=rows,clock_box=box,traces=details_by_rule)
    return out


def controls():
    rows,box = rows_for(6)
    trace = []
    lib["solve"]("both",rows,-box,box,trace)
    order,_,_ = setup(rows,box)
    mid,pq,r,key = trace[0]
    tests = [[],trace[:-1],trace+[trace[-1]]]
    for h in ((mid+1,pq,r,key),(mid,pq[::-1],r,key),(mid,pq,r+1,key),(mid,pq,r,("zero",))):
        tests.append([h,*trace[1:]])
    for trial in tests:
        try:
            replay(rows,box,order,"both",trial)
        except ValueError:
            continue
        raise ValueError("accepted a modified trace")
    # Add an equal slope, remove the endpoint margin, or tie the first pivot.
    tied = [*rows, (rows[3][0],box,rows[2][2]-1,rows[3][3])]
    indices,_,_ = setup(tied,box)
    need(len(highest(tied,indices,(0,1),Bill())[1])==2)
    for bad,limit in [([*rows,rows[3]],box),(rows,1),(tied,box)]:
        try:
            indices,_,_ = setup(bad,limit)
            replay(bad,limit,indices,"both",trace)
        except ValueError:
            continue
        raise ValueError("accepted a broken input")
    return len(tests)+3


def main(full):
    family = {}
    sizes = [*range(6,13),16,24,32,48,64] if full else [6,8,12]
    for m in sizes:
        targets = [[1,m-1,m],[2,3,m],[2,*range(4,m+1)]]
        family[m] = case(*rows_for(m),targets,m==6)
    return dict(order=rules,family=family,seven=case(*seven(),[4,4,5],True),
                split_slopes=old_trials(full),negative_checks=controls())


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--full",action="store_true")
    print(json.dumps(main(parser.parse_args().full),indent=2))
