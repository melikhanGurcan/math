"""Exploratory exact certificates with a split at an attaining ratio.
Construction reads only cells.json and features.json, starting at zero offset.
--replay compares the result with slice-refine.json.
"""
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def require(x):
    if not x:
        raise ValueError("Invalid ratio certificate")


def read(key):
    return json.loads((HERE/(key+".json")).read_text(encoding="utf8"))


def labels_at(cells, data, domain):
    s = list(cells["first"])
    table = {-500:"".join(s)}
    require(len(s)==data["seconds"] and set(s)<=set("OSX"))
    for x in sorted(map(int,cells["changes"])):
        require(-500<x<=500)
        for k,c in cells["changes"][str(x)]:
            require(0<=k<len(s) and c in ("O","S","X") and s[k]!=c)
            s[k] = c
        table[x] = "".join(s)
    require(500 in table)
    keys = sorted(table) if domain=="continuous" else list(range(-500,501,100))
    return keys,[table[max(x for x in table if x<=d)] for d in keys]


def stats(rows,z,path):
    t,u,i,j,k = path
    require(all(type(x) is int for x in path) and 0<=t<u<=len(z))
    require(all(0<=x<len(rows) for x in (i,j,k)))
    y = rows[i][:t]+rows[j][t:u]+rows[k][u:]
    return [y.count("O"),y.count("S"),
            sum(v for c,v in zip(y,z,strict=True) if c=="O"),
            sum(v for c,v in zip(y,z,strict=True) if c=="S")]


def minimum(rows,z,form):
    # Unrestricted cells and a middle segment of length at least one.
    a,b,c,d = form
    price = {"O":(a-c,a,a+c),"S":(b-d,b,b+d),"X":(0,0,0)}
    f = [list(accumulate((price[x][v+1] for x,v in zip(s,z,strict=True)),initial=0))
         for s in rows]
    left = list(map(min,zip(*f)))
    right = list(map(min,zip(*([g[-1]-v for v in g] for g in f))))
    win = None
    for j,row in enumerate(f):
        kept = None
        for u in range(1,len(row)):
            new = left[u-1]-row[u-1]
            if kept is None or new<kept:
                kept,t = new,u-1
            total = kept+row[u]+right[u]
            if win is None or total<win[0]:
                win = (total,t,u,j)
    total,t,u,j = win
    i = next(i for i,g in enumerate(f) if g[t]==left[t])
    k = next(k for k,g in enumerate(f) if g[-1]-g[u]==right[u])
    path = [t,u,i,j,k]
    require(sum(x*y for x,y in zip(form,stats(rows,z,path),strict=True))==total)
    return [total,*path]


def form_at(a,b,r,s):
    rationals = (-(a+s),r*(b+s),Q(1),-r)
    d = lcm(*(t.denominator for t in rationals))
    return tuple(int(t*d) for t in rationals)


def descent(rows,z,path):
    # A zero minimum gives stationarity only. Certification is separate.
    trace = []
    while True:
        n,m,v,w = stats(rows,z,path)
        a,b = Q(v,n),Q(w,m)
        form = form_at(a,b,Q(n,m),Q(0))
        hit = minimum(rows,z,form)
        if hit[0]==0:
            return path,trace,[list(form),hit]
        require(hit[0]<0)
        nn,mm,vv,ww = stats(rows,z,hit[1:])
        require(Q(vv,nn)-Q(ww,mm)<a-b)
        trace.append([list(form),hit])
        path = hit[1:]


def certificate(keys,rows,z):
    cache = {}
    def scan(form):
        if form not in cache:
            cache[form] = minimum(rows,z,form)
        return cache[form]
    counts = [scan(f) for f in ((1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0))]
    p,q,g,h = [hit[0] for hit in counts]
    require(min(p,g)>0)
    start = keys.index(0)
    path,trace,stationary = descent(rows,z,[0,len(z),start,start,start])
    pivot = stats(rows,z,path)
    n,m,v,w = pivot
    lo,knot,hi = Q(p,-h),Q(n,m),Q(-q,g)
    require(lo<=knot<=hi)
    a,b = Q(v,n),Q(w,m)
    def test(r,s):
        f = form_at(a,b,r,s)
        return [list(f),scan(f)]
    cache[tuple(stationary[0])] = stationary[1]
    base = test(knot,Q(0))
    require(base[1][0]==0)
    def side(r,sign):
        shift = Q(0)
        shifts = []
        while True:
            outer = test(r,shift)
            y,*extreme = outer[1]
            if y>=0:
                break
            nn,mm,_,_ = stats(rows,z,extreme)
            slope = r*mm-nn
            require(sign*slope>0)
            shift -= Q(y,outer[0][2])/slope
            shifts.append(outer)
        inner = test(knot,shift)
        require(inner[1][0]==0)
        if shifts:
            last = stats(rows,z,shifts[-1][1][1:])
            require(sum(x*y for x,y in zip(last,outer[0],strict=True))==0)
        return dict(shift=str(shift),outer=outer,inner=inner,violations=shifts)
    sides = [side(lo,-1),side(hi,1)]
    return dict(witness=[str(a-b),*path], offsets=[keys[i] for i in path[2:]],
                statistics=pivot, counts=counts, ratios=list(map(str,(lo,knot,hi))),
                base=base, sides=sides, scans=len(cache), descent=trace)


def counterexample():
    rows,z = ["OOSS","OOOS"],[-1,-1,0,1]
    start = [0,4,0,0,0]
    path,trace,stationary = descent(rows,z,start)
    require(path==start and not trace and stationary[1][0]==0)
    # Only the third label varies, so these are all possible outcomes.
    vals = [stats(rows,z,[0,4,x,x,x]) for x in (0,1)]
    require([Q(v,n)-Q(w,m) for n,m,v,w in vals]==[Q(-3,2),Q(-5,3)])
    return {"stationary":stationary,"outcomes":vals}


def build():
    data,cells = read("features"),read("cells")
    groups = {"single":["ES2011a"],"earlier":["ES2006a","ES2008a","IS1004a",
                                                "IS1005a","TS3007a","TS3008a"]}
    out = {"control":counterexample()}
    for panel,names in groups.items():
        out[panel] = {}
        for name in names:
            rec = data[name]
            out[panel][name] = {}
            for quota in ("10","8"):
                z = ["-0+".index(x)-1 for x in rec["scores"][quota]]
                out[panel][name][quota] = {}
                for domain in ("continuous","grid"):
                    keys,rows = labels_at(cells[name],rec,domain)
                    proof = certificate(keys,rows,z)
                    out[panel][name][quota][domain] = proof
    return out


def main():
    require(sys.argv[1:] in ([],["--replay"]))
    if sys.argv[1:]:
        saved = read("slice-refine")
        require(json.dumps(saved,sort_keys=True)==json.dumps(build(),sort_keys=True))
        print("28 exact certificates replayed")
    else:
        print(json.dumps(build(),sort_keys=True,separators=(",",":")))


if __name__=="__main__":
    main()
