"""Construct affine certificates by supporting pairs. No hull package required."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import runpy
import sys

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE/"ratio.py"))
check,primitive,delta = (base[k] for k in ("check","primitive","delta"))
direct = runpy.run_path(str(HERE/"ratio-direct.py"))


def normalize(x,target):
    n,m,v,w = x
    return Q(n,m),Q(v-target*n,m),Q(-w,m)


def intervals(data):
    # Restrict each spanning pair to where its line supports every row.
    for (x,(s,g,h)),(y,(t,j,k)) in combinations(data.items(),2):
        if s==t:
            continue
        if s>t:
            x,y,s,g,h,t,j,k = y,x,t,j,k,s,g,h
        a,b = (j-g)/(t-s),(k-h)/(t-s)
        l,u = s,t
        for r,c,d in data.values():
            intercept = c-g-(r-s)*a
            slope = d-h-(r-s)*b
            if slope>0:
                l = max(l,-intercept/slope)
            elif slope<0:
                u = min(u,-intercept/slope)
            elif intercept<0:
                break
            if l>=u:
                break
        else:
            yield l,u,x,y,a,b


def cover(active,target,lo,hi):
    data = {x:normalize(x,target) for x in active}
    check(all(delta(x)>=target for x in active))
    left = min(s for s,g,h in data.values())
    right = max(s for s,g,h in data.values())
    check(lo<=left<=right<=hi)
    if left==right==lo==hi:
        return [(lo,hi,(0,0,1,0))],None
    pieces = []
    means = [-d for s,c,d in data.values()]
    if lo<left:
        pieces.append((lo,left,primitive((min(means),0,1,0))))
    choices = list(intervals(data))
    used = 0
    while left<right:
        # Greedy cover, breaking ties lexicographically.
        u,x,y,a,b = max((u,x,y,a,b) for l,u,x,y,a,b in choices if l<=left<u)
        used += 1
        s,g,h = data[x]
        cuts = [left,u]
        if b:
            stationary = -(h+a-s*b)/(2*b)
            if left<stationary<u:
                cuts.insert(1,stationary)
        for r in cuts:
            if g+h*r+(r-s)*(a+b*r)<0:
                nx,mx,_,_ = x
                ny,my,_,_ = y
                dx,dy = r*mx-nx,r*my-ny
                check(dx>0>dy)
                weight = dx/(dx-dy)
                check(delta(base["combine"](x,y,weight))<target)
                return None,[active[x],active[y],str(weight)]
        for l,r in zip(cuts,cuts[1:]):
            pieces.append((l,r,primitive((a,b,1,0))))
        left = u
    check(used<=max(1,3*len(active)-6))
    if right<hi:
        pieces.append((right,hi,primitive((max(means),0,1,0))))
    return pieces,None


def encode(pieces):
    return [[str(l),str(u),*f] for l,u,f in pieces]


def contacts(k):
    # Two endpoint ratios. The k lower bounds touch the upper one at distinct points.
    knots = [1+Q(i,2*(k+1)) for i in range(1,k+1)]
    rows = [(1,1,0,0),(2,1,1,0)]
    tangents = []
    for t in knots:
        b = 1/(2-t)**2
        h = (t-1)**2*b
        rows.append((1,1,h+b,b))
        tangents.append((b*(2-2*t),b))
    crossings = [(a-c)/(d-b) for (a,b),(c,d) in zip(tangents,tangents[1:])]
    ends = [Q(1)]+crossings+[Q(2)]
    affine = []
    for i,(t,(a,b)) in enumerate(zip(knots,tangents,strict=True)):
        check(ends[i]<t<ends[i+1])
        centre = primitive((a,b,1,0))
        affine.extend([(ends[i],t,centre),(t,ends[i+1],centre)])
    fractional = [(l,u,(1,0,2,-1)) for l,u in zip([Q(1)]+knots,knots)]
    fractional.append(affine[-1])
    generated,pair = cover(dict.fromkeys(rows),Q(0),Q(1),Q(2))
    check(pair is None)
    for rec in (affine,fractional,generated):
        direct["verify_pieces"](encode(rec),rows,Q(0))
    check(len(fractional)==k+1 and len(affine)==2*k and len(generated)>=2*k)
    return [k,len(affine),len(fractional),len(generated)]


def ordered(rows,target):
    # Compare squared excess only when both sides of the unsquared test are positive.
    vals = [(Q(n,m),Q(w,m),Q(n,m)*(delta(x)-target)) for x in rows for n,m,v,w in [x]]
    for (s,b,e),(t,d,f) in combinations(vals,2):
        excess = (t-s)*(b-d)-e-f
        if excess>0 and excess**2>4*e*f:
            return False
    return True


def generic():
    # Compare to an independent univariate minimum on every pair segment.
    rng = Random(2026122102)
    good = bad = 0
    for i in range(240):
        rows = sorted({(rng.randint(1,9),rng.randint(1,9),rng.randint(-7,7),rng.randint(-7,7))
                       for _ in range(rng.randint(1,10))})
        target = min(map(delta,rows))
        ratios = [Q(n,m) for n,m,v,w in rows]
        possible = dict(zip(rows,rows,strict=True))
        pieces,pair = cover(possible,target,min(ratios),max(ratios))
        knots,failed = base["knots_or_pair"](possible,target,min(ratios),max(ratios))
        check((pair is None)==(failed is None)==ordered(rows,target))
        if pair is not None:
            x,y,t = pair
            check(delta(base["combine"](x,y,Q(t)))<target)
            bad += 1
        else:
            direct["verify_pieces"](encode(pieces),rows,target)
            good += 1
    return dict(certificates=good,obstructions=bad)


def selected():
    results = {}
    for j,rows,z in base["samples"](False):
        if base["previous"](rows,z)!="open":
            continue
        result = base["solve"](rows,z,cover)
        direct["verify"](rows,z,direct["labels"](rows),result["proof"])
        results[str(j)] = result
    return results


if __name__=="__main__":
    check(len(sys.argv)==1)
    print(base["text"](dict(contacts=[contacts(k) for k in (1,2,3,4,5,8,12,16,24,32)],
                            generic=generic(),earlier=selected())))
