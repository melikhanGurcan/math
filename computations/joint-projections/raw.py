"""Check prefix substitution without the quotient or any of its mask formulas.
We share check.py's 35-state construction.
For a suffix v, take all inverse images of each final test over all prescribed
payment bit vectors on v. Track those two families together. This is finite
because the raw graph is finite. Prepending a digit replaces each inverse
image by its two one-edge preimages, ignoring empty sets and duplicates.
Agreement on each recorded inverse image suffices for equal final sets:
for any fixed bit vector the contributed prefix counts are the union over
that inverse image. The last transformation just adds the vector's weight.
"""
from functools import cache, reduce
from operator import or_
import runpy
from pathlib import Path

g = runpy.run_path(str(Path(__file__).resolve().with_name("check.py")))
init = [g["initial"](z) for z in (False,True)]
edges = [[g["row"](i,d) for d in range(7)] for i,_ in enumerate(g["states"])]
end = tuple((tuple(i for i in range(len(edges)) if g["pair"]([(i,1)])[z]),) for z in [0,1])


@cache
def back(s,d,p):
    return tuple(i for i,row in enumerate(edges) if any(j in s and b==p for j,b in row[d]))


def act(t,d):
    return tuple(tuple(sorted({q for s in v for b in (0,1) if (q:=back(s,d,b))})) for v in t)


def expand(layer):
    return {g["update"](r,d) for r in layer for d in range(7)}


def verify(ok):
    if not ok:
        raise ArithmeticError("failed check")


def height(i):
    return (0,2,1,1,0,0)[g["states"][i][0]]


def main():
    for i,row in enumerate(edges):
        if not g["states"][i][0]:
            continue
        for group in row:
            for j,p in group:
                verify(g["states"][j][0] and 1+height(j) <= height(i)+3*p)
    sets = {end}
    while True:
        new = sets | {act(t,d) for t in sets for d in range(7)}
        if new==sets:
            break
        sets=new
    tests = sorted({s for t in sets for v in t for s in v})
    print(len(edges), "states,",len(sets),"contexts,",len(tests),"tests")

    def key(row):
        return tuple(reduce(or_,(w for i,w in row if i in m),0) for m in tests)

    free, fixed = [{r} for r in init]
    for r in range(1,8):
        old, free, fixed = free, expand(free), expand(fixed)
        if r>=2:
            verify({p for x in old if not ((p:=g["pair"](x))[0]&1)} <=
                   {g["pair"](x) for x in free})
        if r in (3,6):
            a,b=[{p for x in layer if (p:=g["pair"](x))[1] < 2<<(r//3)} for layer in (free,fixed)]
            verify(a==b)
            print("at",r,"matched",len(a),"capped pairs")
    a={key(x) for x in free}
    verify(a <= {key(x) for x in expand(free)})
    print(len(free),"raw extension candidates verified")
    b=[(x,key(x)) for x in fixed]
    cases=0
    for t in sorted(sets):
        pos=tuple(tests.index(s) for sub in t for s in sub)
        minimal={i for s in t[1] for i in s}
        offered={tuple(y[i] for i in pos) for y in a}
        for row,signature in b:
            if all(3*(mask.bit_length()-1) <= 7+height(j) for j,mask in row if j in minimal):
                verify(tuple(signature[i] for i in pos) in offered)
                cases+=1
    print(len(fixed),"raw absent records,",len(sets)*len(fixed),
          "tested,",cases,"live combinations matched")


if __name__=="__main__":
    main()
