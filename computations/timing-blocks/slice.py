"""Lower bounds for two changes by separate centres and ratio intervals.
Run without options for the synthetic examples. --full also needs NumPy.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
study = runpy.run_path(str(HERE/"double.py"))
base, read, tally, check = (study[k] for k in ("base","read","tally","need"))
COUNTS = ((1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(1,1,0,0),(-1,-1,0,0))


def values(rows, scores, path):
    t,u,i,j,k = path
    check(0<=t<u<=len(scores) and all(0<=x<len(rows) for x in (i,j,k)))
    return tally(rows[i][:t]+rows[j][t:u]+rows[k][u:],scores)


def means(stats):
    n,m,v,w = stats
    return Q(v,n),Q(w,m)


def diff(stats):
    a,b = means(stats)
    return a-b


def scaled(a,b,r):
    # v-a*n+r*(b*m-w), scaled to integers
    terms = (-a,b*r,Q(1),-r)
    d = lcm(*(v.denominator for v in terms))
    return tuple(int(x*d) for x in terms)


def dot(form, stats):
    return sum(x*y for x,y in zip(form,stats,strict=True))


def candidates(lo,hi,low,high,total,top):
    return [(n,m) for n in range(lo,hi+1)
            for m in range(max(low,total-n),min(high,top-n)+1)]


def interpolants(data, size, mid_only):
    lo,hi = map(Q,data["span"])
    stride = 8//size
    gap = (hi-lo)/size
    for seg in range(size):
        lines = []
        for key,table in enumerate(data["anchors"]):
            if key and mid_only:
                break
            a,b = map(Q,table["centres"])
            x = Q(table["minima"][stride*seg][0])
            y = Q(table["minima"][stride*(seg+1)][0])
            d = (y-x)/gap if gap else Q(0)
            c = x-d*(lo+gap*seg)
            # For this chord and centre pair, the bound is A+C/n+D/m.
            vals = (a-b,c,d)
            k = lcm(*(z.denominator for z in vals))
            lines.append((*[int(k*t) for t in vals],k))
        yield lines


def minimize(data, pairs, size, mid_only=False):
    lo,hi = map(Q,data["span"])
    # Floor of size*(n/m-lo)/(hi-lo) using only integer products.
    if hi!=lo:
        e,f = lo.numerator,lo.denominator
        g,h = (Q(size)/(hi-lo)).as_integer_ratio()
    pieces = list(interpolants(data,size,mid_only))
    winner = None
    for n,m in pairs:
        seg = min(size-1,(n*f-e*m)*g//(m*f*h)) if lo!=hi else 0
        check(0<=seg<size)
        best,scale = None,None
        for a,c,d,k in pieces[seg]:
            value = a*n*m+c*m+d*n
            if best is None or value*scale>best*k:
                best,scale = value,k
        if winner is None or best*winner[1]<winner[0]*scale*n*m:
            winner = best,scale*n*m,n,m
    return [str(Q(winner[0],winner[1])),*winner[2:]]


def certify(oracle, nominal, prior):
    count_records = [oracle(form) for form in COUNTS]
    bounds = [x[0]*(-1)**i for i,x in enumerate(count_records)]
    if min(bounds[0],bounds[2])<=0:
        return {"counts":count_records,"status":"empty class possible"}
    pairs = candidates(*bounds)
    nums = {Q(n,m) for n,m in pairs}
    lo,hi = min(nums),max(nums)
    knots = [lo+(hi-lo)*i/8 for i in range(9)]
    mid = sum(means(nominal))/2
    record = dict(counts=count_records, pairs=len(pairs), ratios=len(nums),
                  span=[str(lo),str(hi)], anchors=[])
    for a,b in ((mid,mid),means(nominal),means(prior),(Q(-1),Q(1))):
        minima = []
        for r in knots:
            form = scaled(a,b,r)
            val,*path = oracle(form)
            minima.append([str(Q(val,form[2])),*path])
        record["anchors"].append(dict(centres=[str(a),str(b)],minima=minima))
    levels = [minimize(record,pairs,1,True)]
    levels += [minimize(record,pairs,size) for size in (1,2,4,8)]
    results = [Q(x[0]) for x in levels]
    check(results==sorted(results) and results[-1]<=min(diff(nominal),diff(prior)))
    record["levels"] = levels
    return record


def direct(rows, scores, constant=False):
    seq = []
    n = len(scores)
    for i,j,k in product(range(len(rows)),repeat=3):
        if constant and not i==j==k:
            continue
        for t in range(n):
            for u in range(t+1,n+1):
                path = [t,u,i,j,k]
                seq.append((values(rows,scores,path),path))
    def solve(form):
        return min([dot(form,s),*p] for s,p in seq)
    exact = min((diff(s) for s,_ in seq if all(s[:2])),default=None)
    baseline = tally(rows[0],scores)
    data = certify(solve,baseline,baseline)
    if "levels" in data:
        check(all(min(s[:2])>0 and Q(data["levels"][-1][0])<=diff(s) for s,p in seq))
    data["schedules"] = len(seq)
    data["exact_defined"] = str(exact) if exact is not None else None
    return data


def examples():
    rows = ["OOOO"+"SSSS"+tail*6 for tail in ("SX","XO")]
    z = (1,)*4+(-1,)*4+(1,-1)*6
    odd = direct(rows,z)
    check(odd["exact_defined"]==odd["levels"][-1][0]=="1/7")
    check(odd["schedules"]==1680 and -odd["counts"][-1][0]==15)
    # Endpoints x,y have the counts and sums (2,6,2,4), (6,2,-4,-2).
    # A third row realizes their average counts, with different sums.
    trap = direct(["OOSSSSXXXXXXSS","XXXXXXOOOOSSOO","OOOOXXSSSSXXXX"],
                  (1,)*6+(-1,)*6+(0,)*2,True)
    check(trap["exact_defined"]=="1/3" and Q(trap["levels"][-1][0])<=Q(-1,2))
    reversal = direct(["OSSOS","SOSOO"],(-1,-1,-1,0,0))
    check(reversal["exact_defined"]=="-1/6")
    empty = direct(["OS","XX"],(1,-1))
    check(empty["status"]=="empty class possible")
    point = direct(["OS","SO"],(1,-1),True)
    check(point["span"]==["1","1"] and point["levels"][-1][0]=="-2")
    return dict(odd=odd,mixture=trap,reversal=reversal,empty=empty,single_ratio=point)


def forward(rows,scores):
    """All triples are allowed. Linear cost minimum in O(HN) arithmetic."""
    import numpy as np
    labels = np.array([list(row) for row in rows])
    z = np.array(scores,dtype=np.int64)
    o,s = labels=="O",labels=="S"
    h,n = labels.shape
    prefix = np.zeros((4,h,n+1),dtype=np.int64)
    for f,weights in zip(prefix,(o,s,o*z,s*z),strict=True):
        np.cumsum(weights,axis=1,dtype=np.int64,out=f[:,1:])
    def solve(form):
        check(16*n*sum(abs(x) for x in form)<2**63)
        f = sum(c*arr for c,arr in zip(form,prefix,strict=True) if c)
        g = f[:,n,None]-f
        left = f.min(axis=0)-f
        best = np.minimum.accumulate(left[:,:-1],axis=1)
        cost = best+f[:,1:]+g[:,1:].min(axis=0)
        u = n-int(np.argmin(cost.min(axis=0)[::-1]))
        j = int(np.argmin(cost[:,u-1]))
        t = int(np.argmin(left[j,:u]))
        i = int(np.argmin(f[:,t]))
        k = int(np.argmin(g[:,u]))
        total = int(cost[j,u-1])
        path = [t,u,i,j,k]
        check(dot(form,values(rows,scores,path))==total)
        return [total,*path]
    return solve


def meetings():
    data,cells,earlier,exact = map(read,("features.json","cells.json","sign-full.json","double-full.json"))
    for panel,names in (("single",base["NEW"]),("earlier",base["OLD"])):
        out = {}
        for name in names:
            labels = base["decode"](data[name],cells[name])
            out[name] = {}
            for quota in ("10","8"):
                scores = ["-0+".index(z)-1 for z in data[name]["scores"][quota]]
                out[name][quota] = {}
                for domain in ("grid","continuous"):
                    old = earlier[panel][name][quota][domain+"2000"]
                    pts = sorted(labels) if domain=="continuous" else range(-500,501,100)
                    rows = [labels[max(x for x in labels if x<=p)] for p in pts]
                    prior = values(rows,scores,old["observed"][1])
                    check(diff(prior)==Q(old["observed"][0]))
                    rec = certify(forward(rows,scores),tally(labels[0],scores),prior)
                    best = Q(rec["levels"][-1][0])
                    check(old["margin"] is None or Q(rec["levels"][0][0])>=Q(old["margin"]))
                    pool = [old["observed"][1]]+[x[1:] for x in rec["counts"]]
                    pool += [hit[1:] for a in rec["anchors"] for hit in a["minima"]]
                    upper,path = min((diff(values(rows,scores,p)),p) for p in pool)
                    check(best<=upper and (upper<0 or best>0))
                    rec["witness"] = [str(upper),*path]
                    if domain=="grid":
                        profile = exact[panel][name][quota]["grid"]["profiles"]
                        value = Q(next(x[3][0][0][0] for x in profile if x[0]==4000))
                        check(best<=value==upper)
                    out[name][quota][domain] = rec
                    print(name,quota,domain,"tight" if upper==best else "gap",file=sys.stderr,flush=True)
        yield panel,out


def main():
    check(sys.argv[1:] in ([],["--full"]))
    check(sha256((HERE/"slice-plan.md").read_bytes()).hexdigest()==
          "6c4b90598aebea12e321812a70f9205f1de5a026b24cbac479dcf002b379ec3c")
    output = {"synthetic":examples()}
    if sys.argv[1:]:
        output.update(meetings())
    print(json.dumps(output,sort_keys=True,separators=(",",":")))


if __name__=="__main__":
    main()
