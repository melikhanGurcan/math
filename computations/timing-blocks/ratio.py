"""Exact contrast certificates from linear minima on two-change profiles.

No table or previous solution is used by solve. The command line rebuilds
selected earlier inputs, and --full also runs the additional short profiles.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import accumulate, combinations
from math import gcd, lcm
from pathlib import Path
from random import Random
import json
import sys


def check(test):
    if not test:
        raise ValueError("invalid calculation")


def text(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)


def delta(x):
    n,m,v,w = x
    return Q(v,n)-Q(w,m)


def combine(x,y,t):
    return tuple(a+t*(b-a) for a,b in zip(x,y,strict=True))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def primitive(terms):
    scale = lcm(*(x.denominator for x in terms))
    form = tuple(int(x*scale) for x in terms)
    divisor = gcd(*form) or 1
    return tuple(x//divisor for x in form)


def string(rows,path):
    t,u,i,j,k = path
    return rows[i][:t]+rows[j][t:u]+rows[k][u:]


def stats(rows,z,path):
    y = string(rows,path)
    return tuple(y.count(c) for c in "OS")+tuple(
        sum(v for x,v in zip(y,z,strict=True) if x==c) for c in "OS")


def oracle(rows,z,fixed):
    """Cache primitive directions. A mismatch costs more than any objective spread."""
    cache = {}

    def minimize(key):
        a,b,c,d = key
        prices = [{"O":a+c*v,"S":b+d*v,"X":0} for v in z]
        fee = 1+sum(max(p.values())-min(p.values()) for p in prices)
        for j,value in fixed.items():
            for x in "OSX":
                if x!=value:
                    prices[j][x] += fee
        prefix = [list(accumulate((p[x] for x,p in zip(row,prices,strict=True)),initial=0))
                  for row in rows]
        left = list(map(min,zip(*prefix)))
        right = list(map(min,zip(*([f[-1]-v for v in f] for f in prefix))))
        best = None
        for j,f in enumerate(prefix):
            kept = None
            for u in range(1,len(f)):
                new = left[u-1]-f[u-1]
                if kept is None or new<kept:
                    kept,t = new,u-1
                cost = kept+f[u]+right[u]
                if best is None or cost<best[0]:
                    best = cost,t,u,j
        cost,t,u,j = best
        i = next(i for i,f in enumerate(prefix) if f[t]==left[t])
        k = next(k for k,f in enumerate(prefix) if f[-1]-f[u]==right[u])
        path = [t,u,i,j,k]
        if any(string(rows,path)[p]!=x for p,x in fixed.items()):
            return None
        x = stats(rows,z,path)
        check(cost==dot(key,x))
        return x,path

    def query(terms):
        key = primitive(terms)
        if key not in cache:
            cache[key] = minimize(key)
        return cache[key]
    return query,cache


COUNTS = ((1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,-1,0,0))


def previous(rows,z):
    """Two constant centres as in slice-refine.py, allowing larger integer scores."""
    query,_ = oracle(rows,z,{})
    hits = [query(f)[0] for f in COUNTS]
    if min(hits[0][0],hits[1][1])==0:
        return "empty"
    lo,hi = Q(hits[0][0],hits[3][1]),Q(hits[2][0],hits[1][1])
    x = stats(rows,z,[0,len(z),0,0,0])
    while True:
        n,m,v,w = x
        a,b,k = Q(v,n),Q(w,m),Q(n,m)
        def test(r,s):
            f = (-(a+s),r*(b+s),1,-r)
            y,_ = query(f)
            return y,dot(f,y)
        y,value = test(k,0)
        if value==0:
            break
        if delta(y)>=delta(x):
            return "open"
        x = y
    for r in (lo,hi):
        s = Q(0)
        while True:
            y,value = test(r,s)
            if value>=0:
                break
            slope = r*y[1]-y[0]
            if not slope:
                return "open"
            s -= value/slope
        if test(k,s)[1]<0:
            return "open"
    return str(delta(x))


def knots_or_pair(active,target,lo,hi):
    """Include tangencies of pair segments. Strict failures produce witnesses."""
    p,q = target.as_integer_ratio()
    def f(x):
        n,m,v,w = x
        return q*(m*v-n*w)-p*n*m
    knots = {lo,hi}|{Q(x[0],x[1]) for x in active}
    for x,y in combinations(active,2):
        a = f(tuple(t-s for s,t in zip(x,y,strict=True)))
        c = f(x)
        b = f(y)-c-a
        if a>0 and -2*a<b<0 and b*b>=4*a*c:
            t = Q(-b,2*a)
            mixed = combine(x,y,t)
            if b*b>4*a*c:
                check(delta(mixed)<target)
                return None,[active[x],active[y],str(t)]
            knots.add(mixed[0]/mixed[1])
    return sorted(knots),None


def tests(target,l,u,centre):
    """Polarized coefficients of (c+dr)G+(a+br)(rm-n) in (n,m,v,w) order."""
    a,b,c,d = centre
    for x,y in ((l,l),(l,u),(u,u)):
        h = (x+y)/2
        yield (-(target*(c+d*h)+a+b*h),a*h+b*x*y,c+d*h,-c*h-d*x*y)


def choose(active,target,l,u):
    # A constant centre can be tested by intersecting half-lines at the ends.
    low = high = None
    for n,m,v,w in active:
        for r in (l,u):
            g = v-target*n-r*w
            d = r*m-n
            if d>0 and (low is None or -g>low*d):
                low = -g/d
            if d<0 and (high is None or -g>high*d):
                high = -g/d
            check(d or g>=0)
    if low is None or high is None or low<=high:
        z = low if low is not None and low>0 else high if high is not None and high<0 else 0
        return primitive((z,0,1,0))
    # Try the bound of each active row, with the positive denominator.
    for n,m,v,w in active:
        if l*m>n:
            centre = primitive((target*n-v,w,-n,m))
        elif u*m<n:
            centre = primitive((v-target*n,-w,n,-m))
        else:
            continue
        if all(dot(f,x)>=0 for f in tests(target,l,u,centre) for x in active):
            return centre
    return None


def pieces(active,target,knots):
    stack = list(zip(knots,knots[1:]))[::-1] or [(knots[0],knots[0])]
    while stack:
        l,u = stack.pop()
        centre = choose(active,target,l,u)
        if centre is not None:
            yield l,u,centre
        else:
            check(l<u)
            mid = (l+u)/2
            stack.extend([(mid,u),(l,mid)])


def fractional(active,target,lo,hi):
    knots,pair = knots_or_pair(active,target,lo,hi)
    return (None,pair) if pair else (pieces(active,target,knots),None)


def solve(rows,z,cover=fractional):
    """Inputs are the profile and scores alone. Splits partition all labelled paths."""
    check(rows and z and all(len(s)==len(z) and set(s)<=set("OSX") for s in rows))
    check(all(type(v) is int for v in z))
    work = Counter()
    def node(fixed):
        query,cache = oracle(rows,z,fixed)
        def finish(proof):
            work["scans"] += len(cache)
            return proof
        active = {}
        hits = []
        for f in COUNTS:
            result = query(f)
            if result is None:
                return finish(None)
            x,path = result
            if min(x[:2])==0:
                return finish({"empty":path})
            active[x] = path
            hits.append(x)
        lo,hi = Q(hits[0][0],hits[3][1]),Q(hits[2][0],hits[1][1])
        while True:
            work["rounds"] += 1
            pivot = min(active,key=delta)
            target = delta(pivot)
            intervals,pair = cover(active,target,lo,hi)
            if pair is not None:
                work["trial_pairs"] += 1
                x,y = [string(rows,path) for path in pair[:2]]
                j = next(j for j,(p,q) in enumerate(zip(x,y,strict=True)) if p!=q)
                check(j not in fixed)
                children = {c:node({**fixed,j:c}) for c in "OSX"}
                best = min((rec for rec in children.values() if rec),key=lambda a:Q(a["value"]))
                if Q(best["value"])<target:
                    # A tentative obstruction can disappear at a better level.
                    path = best["path"]
                    active[stats(rows,z,path)] = path
                    continue
                check(Q(best["value"])==target)
                return finish(dict(path=active[pivot],value=str(target),
                                   pair=pair,position=j,children=children))
            proof = []
            for l,u,centre in intervals:
                for form in tests(target,l,u,centre):
                    x,path = query(form)
                    if dot(form,x)<0:
                        check(x not in active)
                        active[x] = path
                        break
                else:
                    proof.append([str(l),str(u),*centre])
                    continue
                break
            else:
                return finish(dict(path=active[pivot],value=str(target),pieces=proof))
    return dict(proof=node({}),work=dict(work))


def samples(fresh):
    rng = Random(2026122101 if fresh else 2026122004)
    for j in range(1024 if fresh else 640):
        n = rng.randint(3,13) if fresh else rng.randint(2,9)
        h = rng.randint(2,5) if fresh else rng.randint(2,4)
        rows = ["".join(rng.choices("OSX",weights=(3,3,1),k=n)) for _ in range(h)]
        if j%2:
            rows = ["OS"+r[2:] for r in rows]
        scores = [rng.choice((-2,-1,0,1,2) if fresh else (-1,0,1)) for _ in range(n)]
        yield j,rows,scores


def size(proof):
    if "pieces" in proof:
        return len(proof["pieces"])
    return sum(size(p) for p in proof["children"].values() if p)


def panel(fresh):
    counts = Counter()
    records = {}
    digest = sha256()
    for j,rows,z in samples(fresh):
        before = previous(rows,z)
        counts["profiles"] += 1
        counts[before if before in ("empty","open") else "earlier_exact"] += 1
        if not fresh and before!="open":
            continue
        result = solve(rows,z)
        proof = result["proof"]
        digest.update((text([j,result])+"\n").encode())
        if "empty" in proof:
            check(before=="empty")
            counts["rejected"] += 1
            continue
        check(before=="open" or before==proof["value"])
        counts["exact"] += 1
        counts["negative"] += int(Q(proof["value"])<0)
        counts["zero"] += int(Q(proof["value"])==0)
        counts["pieces"] += size(proof)
        counts["split" if "pair" in proof else "single"] += 1
        counts["max_scans"] = max(counts["max_scans"],result["work"]["scans"])
        counts.update(result["work"])
        if not fresh or "pair" in proof:
            records[str(j)] = result
    return dict(counts=dict(counts),records=records,sha256=digest.hexdigest())


def main():
    check(sys.argv[1:] in ([],["--full"]))
    plan = Path(__file__).with_name("ratio-plan.md")
    check(sha256(plan.read_bytes()).hexdigest()==
          "db4be22af26644431f3e089a86634659d16ff90ee0f2a6e6102c4a8454047e99")
    out = dict(control=solve(["OSOS","OSSO"],[1,-1,0,0]),earlier=panel(False))
    if sys.argv[1:]:
        out["additional"] = panel(True)
    print(text(out))


if __name__=="__main__":
    main()
