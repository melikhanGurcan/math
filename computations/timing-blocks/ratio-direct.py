"""Direct replay on short profiles. Enumerate paths and verify each proof tree.

The generator supplies certificates. Here the lower-bound check works on the
actual labels, uses three function evaluations and tests interior minima.
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent


def check(test):
    if not test:
        raise ValueError("certificate rejected")


def trials(fresh):
    rng = Random(2026122101 if fresh else 2026122004)
    for j in range(1024 if fresh else 640):
        n = rng.randrange(3,14) if fresh else rng.randrange(2,10)
        h = rng.randrange(2,6) if fresh else rng.randrange(2,5)
        rows = []
        for _ in range(h):
            row = "".join(rng.choices(("O","S","X"),cum_weights=(3,6,7),k=n))
            rows.append("OS"+row[2:] if j%2 else row)
        bound = 2 if fresh else 1
        z = [rng.randrange(-bound,bound+1) for _ in range(n)]
        yield j,rows,z


def labels(rows):
    n = len(rows[0])
    return {a[:t]+b[t:u]+c[u:] for a,b,c in product(rows,repeat=3)
            for u in range(1,n+1) for t in range(u)}


def tally(s,z):
    groups = [[z[i] for i,x in enumerate(s) if x==c] for c in "OS"]
    return tuple(map(len,groups))+tuple(map(sum,groups))


def contrast(x):
    n,m,v,w = x
    return Q(m*v-n*w,n*m)


def verify_pieces(pieces,stats,target):
    ratios = {Q(n,m) for n,m,_,_ in stats}
    check(pieces and Q(pieces[0][0])<=min(ratios) and Q(pieces[-1][1])>=max(ratios))
    prev = None
    for left,right,a,b,c,d in pieces:
        l,u = Q(left),Q(right)
        check((prev is None or l==prev) and l<=u and min(c+d*l,c+d*u)>0)
        prev = u
        for n,m,v,w in stats:
            def evaluate(r):
                centre = Q(a+b*r,c+d*r)
                return (v-(target+centre)*n+r*(centre*m-w))*(c+d*r)
            start,mid,end = map(evaluate,[l,(l+u)/2,u])
            check(min(start,end,2*mid-(start+end)/2)>=0)
            # Fit a quadratic on [0,1] and test an interior minimum separately.
            A = 2*(start+end-2*mid)
            B = end-start-A
            if A>0 and -2*A<B<0:
                check(evaluate(l-(u-l)*B/(2*A))>=0)
    return len(pieces)


def verify(rows,z,possible,proof):
    if not possible:
        check(proof is None)
        return 0
    check(proof is not None)
    def witness(path):
        t,u,i,j,k = path
        check(all(type(a) is int for a in path) and 0<=t<u<=len(z))
        check(min(i,j,k)>=0 and max(i,j,k)<len(rows))
        s = rows[i][:t]+rows[j][t:u]+rows[k][u:]
        check(s in possible)
        return tally(s,z)
    stats = {tally(s,z) for s in possible}
    if any(min(x[:2])==0 for x in stats):
        check(set(proof)=={"empty"} and min(witness(proof["empty"])[:2])==0)
        return 0
    check("value" in proof and "path" in proof)
    target = Q(proof["value"])
    check(contrast(witness(proof["path"]))==target==min(map(contrast,stats)))
    if "pieces" in proof:
        check(set(proof)=={"path","value","pieces"})
        return verify_pieces(proof["pieces"],stats,target)
    check(set(proof)=={"path","value","pair","position","children"})
    left,right,t = proof["pair"]
    t = Q(t)
    check(0<t<1)
    mixed = [(1-t)*x+t*y for x,y in zip(witness(left),witness(right),strict=True)]
    check(contrast(mixed)<target)
    j = proof["position"]
    check(type(j) is int and 0<=j<len(z) and len({s[j] for s in possible})>1)
    check(set(proof["children"])==set("OSX"))
    return sum(verify(rows,z,{s for s in possible if s[j]==c},child)
               for c,child in proof["children"].items())


def failures(first,second):
    tests = 0
    def reject(rows,z,proof):
        nonlocal tests
        try:
            verify(rows,z,labels(rows),proof)
        except ValueError:
            tests += 1
        else:
            raise ValueError("fault accepted")
    for key,val in (("path",[0,0,0,0,0]),("value","2"),("pieces",first["pieces"][:1])):
        reject(["OSOS","OSSO"],[1,-1,0,0],{**first,key:val})
    for i,k,new in ((1,0,"3/2"),(0,2,100),(0,4,-100)):
        copy = deepcopy(first)
        copy["pieces"][i][k] = new
        reject(["OSOS","OSSO"],[1,-1,0,0],copy)
    for field,k,new in (("pair",2,"0"),("children","S",None)):
        copy = deepcopy(second)
        copy[field][k] = new
        reject(["OSO","OSS"],[1,-1,0],copy)
    x = deepcopy(second)
    x["position"] = 1
    reject(["OSO","OSS"],[1,-1,0],x)
    return tests


def replay(fresh,table,search,old):
    count = Counter()
    digest = sha256()
    saved = set()
    paths = 0
    for j,rows,z in trials(fresh):
        possible = labels(rows)
        paths += len(rows)**3*(len(z)*(len(z)+1)//2)
        stats = {tally(s,z) for s in possible}
        empty = min(min(x[:2]) for x in stats)==0
        before = search["previous"](rows,z)
        if not fresh:
            try:
                reference = old["certificate"](list(range(len(rows))),rows,z)["witness"][0]
            except ValueError:
                reference = "empty" if empty else "open"
            check(reference==before)
        check((before=="empty")==empty)
        if not empty:
            check(before=="open" or Q(before)==min(map(contrast,stats)))
        count["profiles"] += 1
        count[before if before in ("open","empty") else "earlier_exact"] += 1
        if not fresh and before!="open":
            continue
        result = search["solve"](rows,z)
        proof = result["proof"]
        digest.update((json.dumps([j,result],sort_keys=True,separators=(",",":"))+"\n").encode())
        pieces = verify(rows,z,possible,proof)
        if empty:
            count["rejected"] += 1
            continue
        if not fresh or "pair" in proof:
            check(result==table["records"][str(j)])
            saved.add(str(j))
        count["pieces"] += pieces
        count["exact"] += 1
        count["negative"] += int(Q(proof["value"])<0)
        count["zero"] += int(Q(proof["value"])==0)
        count["single" if "pieces" in proof else "split"] += 1
        count["max_scans"] = max(count["max_scans"],result["work"]["scans"])
        count.update(result["work"])
    check(digest.hexdigest()==table["sha256"] and saved==set(table["records"]))
    check(dict(count)==table["counts"])
    print("additional" if fresh else "earlier",paths,"paths,",count["exact"],
          "certified minima,",count["split"],"root splits,",count["pieces"],"pieces")


def main():
    check(len(sys.argv)==1)
    data = json.loads((HERE/"ratio-full.json").read_text())
    check({k:data[k] for k in ("control","earlier")}==json.loads((HERE/"ratio.json").read_text()))
    verify(["OSOS","OSSO"],[1,-1,0,0],labels(["OSOS","OSSO"]),data["control"]["proof"])
    errors = failures(data["control"]["proof"],data["earlier"]["records"]["275"]["proof"])
    print(errors,"altered certificates rejected")
    search = runpy.run_path(str(HERE/"ratio.py"))
    old = runpy.run_path(str(HERE/"slice-refine.py"))
    for fresh,name in enumerate(("earlier","additional")):
        replay(bool(fresh),data[name],search,old)


if __name__=="__main__":
    main()
