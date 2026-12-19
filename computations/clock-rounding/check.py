"""Exact cross-check by partitioning both clock phases at every rounding tie."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
HALF = F(1,2)


def phases(x):
    cuts = sorted({(k+HALF-z)%2 for k in (0,1) for z in x})
    mids = [(a+b)/2 for a,b in zip(cuts,cuts[1:]+[cuts[0]+2])]
    return {tuple(round(z+t) for z in x) for t in cuts+mids}


def width(v):
    return max(v)-min(v)


def quota(v, k):
    u=sorted(v)
    return min(u[a+k-1]-u[a] for a in range(len(v)+1-k) if u[a]<=v[0]<=u[a+k-1])


def row(x,p):
    n=len(p)
    q=[a+b for a,b in zip(p,x)]
    left,right=phases(p),phases(q)
    variants={tuple(b-a for a,b in zip(l,r)) for l,r in product(left,right)}
    at_zero=[round(b)-round(a) for a,b in zip(p,q)]
    if tuple(at_zero) not in variants:
        raise ValueError("Missing zero phase")
    matrix=[[round(HALF+q[i]-q[j])+round(HALF+p[j]-p[i])
             for j in range(n)] for i in range(n)]
    for i,j in product(range(n),repeat=2):
        if matrix[i][j]!=max(v[i]-v[j] for v in variants):
            raise ValueError("Phase extrema disagree")
    for k in range(1,n+1):
        sts=[(0,)+t for t in combinations(range(1,n),k-1)]
        def pick(v):
            return min(width([v[i] for i in S]) for S in sts)
        a=pick(x)
        lag=pick(list(map(round,x)))
        z=pick(at_zero)
        fixed=min(max(matrix[i][j] for i in S for j in S) for S in sts)
        adaptive=max(quota(v,k) for v in variants)
        if not (a<=fixed<=a+2 and z<=adaptive<=fixed and abs(z-a)<=2):
            raise ValueError("Unexpected extremum")
        yield a,lag,z,adaptive,fixed


def toy():
    # First point mandatory, keep at least two. Both ties and open cells count.
    p=list(map(F,["0","1","7/4","1","2","1"]))
    q=list(map(F,["0","1","1","7/4","1","2"]))
    v=list(row([b-a for a,b in zip(p,q)],p))[1]
    if v[-2:]!=(0,2):
        raise ValueError("Expected the sharp difference")
    return [str(t) for t in v]


def main():
    dx=json.loads((HERE.parent/"robust-shifts"/"differences.json").read_text())
    residues=json.loads((HERE/"residues.json").read_text())
    if len(dx)!=96 or len(residues)!=96:
        raise ValueError("Wrong source dimensions")
    cases=[list(row(list(map(F,x)),list(map(F,p)))) for x,p in zip(dx,residues)]
    labels=["original","round_lag","two_clocks_zero","adaptive","fixed"]
    result=[]
    for k,items in enumerate(zip(*cases),1):
        accepted=[[i for i,v in enumerate(items) if v[j]<=8] for j in range(5)]
        result.append(dict(kept=k,pass_counts=dict(zip(labels,map(len,accepted))),
            added_at_zero=sorted(set(accepted[2])-set(accepted[0])),
            lost_at_zero=sorted(set(accepted[0])-set(accepted[2])),
            adaptive_only=sorted(set(accepted[3])-set(accepted[4])),
            gap_histogram=dict(sorted(Counter(v[4]-v[3] for v in items).items()))))
    return dict(rows=len(cases),ordered_pairs=len(cases)*49,quotas=result,toy=toy())

if __name__=="__main__":
    print(json.dumps(main(),indent=2))
