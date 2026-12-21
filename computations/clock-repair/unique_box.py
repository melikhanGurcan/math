"""Closed rational boxes for seven rows. Integer interval bounds only."""
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).with_name("unique.py")))
base, need = source["base"], source["need"]


class Bound:
    def __init__(self, lo, hi):
        need(type(lo) is int and type(hi) is int and lo <= hi)
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        return Bound(self.lo+other.lo,self.hi+other.hi)

    def __sub__(self, other):
        return Bound(self.lo-other.hi,self.hi-other.lo)

    def __mul__(self, other):
        v = [x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return Bound(min(v),max(v))


def point(x):
    return Bound(x,x)


def scalar(rows,box,key):
    kind = key[0]
    if kind=="zero":
        return point(0),point(1)
    i,j = key[1:3]
    a,b,s,w = rows[i]
    c,d,t,v = rows[j]
    if kind=="edge":
        return a-d+(s-t)*point(box if i<j else -box),w+v
    e,f,u,z = rows[key[3]]
    den = (u-t)*w+(u-s)*v+(t-s)*z
    if kind=="upper":
        return (u-s)*c-(u-t)*b-(t-s)*f,den
    need(kind=="lower")
    return (u-t)*a+(t-s)*e-(u-s)*d,den


def difference(x,y):
    return x[0]*y[1]-x[1]*y[0]


def check(data,box,report,scale):
    """Enclose each of the 28 coordinates in [x-1/scale, x+1/scale]."""
    need(type(scale) is int and scale>0)
    rows = [[Bound(scale*x-1,scale*x+1) for x in row] for row in data]
    for i,(a,b,s,w) in enumerate(rows):
        need(a.hi < b.lo and w.lo > 0)
        if i:
            need(rows[i-1][2].hi < s.lo)
    intervals = {k:scalar(rows,box,k) for k in base["keys"](data)}
    need(all(t.lo>0 for d,t in intervals.values()))
    visited = {("zero",)}
    pivots = {}
    for path in report["traces"].values():
        start = ("zero",)
        for move in path:
            need(len(move["attainers"])==1)
            pivot = tuple(move["pivot"])
            need(pivots.setdefault(start,pivot)==pivot)
            start = tuple(move["attainers"][0])
            visited.add(start)
        need(start==("lower",0,4,6))
    signs = winners = 0
    for key in sorted(visited):
        d,t = intervals[key]
        for other,ratio in intervals.items():
            if other==key:
                continue
            gap = difference((d,t),ratio)
            need(gap.lo>0 or gap.hi<0)
            if key==("lower",0,4,6) or (key==("zero",) and other[0]=="edge"):
                need(gap.lo>0)
            signs += 1
        if key not in pivots:
            continue
        def candidate(i,j):
            a,_,s,w = rows[i]
            _,b,u,v = rows[j]
            return (a-b)*t-(w+v)*d,(u-s)*t
        best = candidate(*pivots[key])
        need((best[0]+point(box)*best[1]).lo>0 and (point(box)*best[1]-best[0]).lo>0)
        for i,j in combinations(range(len(rows)),2):
            if (i,j)!=pivots[key]:
                need(difference(best,candidate(i,j)).lo>0)
                winners += 1
    return dict(coordinates=4*len(rows),radius=f"1/{scale}",scalar_keys=len(intervals),
                visited=len(visited),comparisons=signs,failed_scans=len(pivots),
                pivot_comparisons=winners,updates=report["updates"])


if __name__=="__main__":
    rows,box = source["seven"]()
    record = source["case"](rows,box,[4,4,5],True)
    result = check(rows,box,record,100)
    try:
        check(rows,box,record,80)
    except ValueError:
        result["inconclusive_radius"] = "1/80"
    else:
        raise ValueError("wider box now passes")
    print(json.dumps(result,indent=2))
