"""Distinct count ratios in Section 29. Run python3 -IB distinct.py here."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import runpy

base = runpy.run_path(str(Path(__file__).with_name("anchor.py")))


def check(test):
    if not test:
        raise ValueError("distinct ratio check failed")


def shifted(T, c, reverse):
    src = base["family"](T, c)
    rows = src[:2]
    for j, t in enumerate(T):
        s = 1 + (T[0]-1)/(j+2) if reverse else (1+t)/2
        check(1 < s < t < 2)
        a, b = (t-s)**2/(2-t)**2, (2-s)/(2-t)**2
        row = (s, 1, a+s*b, b)
        check(row == tuple((2-s)*v+(s-1)*w for v,w in zip(src[j+2], src[1], strict=True)))
        rows.append(row)
    check(len({Q(n,m) for n,m,_,_ in rows}) == len(rows))
    return rows


def binary(rows, parts):
    # A common number of retained positions on disjoint blocks.
    # Count ones and zeros symbolically, without allocating the blocks.
    scale = max(Q(x,y) for n,m,v,w in rows for x,y in ((v,n),(w,m)))
    check(scale >= 1)
    norm = [tuple(Q(a,n+m) for a in (n,m,v/scale,w/scale)) for n,m,v,w in rows]
    length = lcm(*(x.denominator for row in norm for x in row))
    result = []
    for row in norm:
        n,m,v,w = (x*length for x in row)
        check(all(x.denominator == 1 for x in (n,m,v,w)))
        check(n+m == length and 0 <= v <= n and 0 <= w <= m)
        result.append(tuple(map(int, (n,m,v,w))))
    for p in parts:
        small = [(l,u,base["normal"]((a,b,d*scale,e*scale))) for l,u,(a,b,d,e) in p]
        verify(small, result)
    return length


def verify(pieces, rows):
    check(base["explicit"](pieces,rows) == base["reader"](base["encode"](pieces),rows,Q(0)))


def sweep_example():
    T, c = [Q(4,3)], Q(0)
    rows = shifted(T,c,False)
    best = base["construct"](T,c)[0]
    routine = base["previous"]["cover"]
    output, bad = routine({x:i for i,x in enumerate(rows)}, Q(0),Q(1),Q(2))
    check(bad is None and len(best)==2 and len(output)==4)
    check([u for _,u,_ in output] == [Q(10,9),Q(7,6),Q(4,3),Q(2)])
    verify(output,rows)
    verify(best,rows)
    return {"rows": [list(map(str,r)) for r in rows],
            "optimal": base["encode"](best), "routine": base["encode"](output)}


def main():
    grid = tuple(1+Q(i,6) for i in range(1,6))
    panel = [T for k in range(1,5) for T in combinations(grid,k)]
    panel += [(Q(10001,10000),Q(19999,10000)),
              tuple(1+Q(i,17) for i in range(1,17))]
    counts = Counter()
    peak = 0
    for T in panel:
        k = len(T)
        t = T[0]
        edge = (3-2*t)/(2-t)**2
        for reverse in (False,True):
            for c in (edge-1,edge,(1+edge)/2,Q(1)):
                rows = shifted(T,c,reverse)
                parts = base["construct"](T,c)
                check([len(p) for p in parts] == [2*k+int(c>edge),k+1])
                for p in parts:
                    verify(p,rows)
                counts["feasible"] += 1
                counts["extra"] += int(c>edge)
                if c == 1:
                    peak = max(peak,binary(rows,parts))
                    counts["binary"] += 1
            c = Q(10001,10000)
            rows = shifted(T,c,reverse)
            weight = (c-1)/(2*c)
            n,m,v,w = ((1-weight)*x+weight*y for x,y in zip(*rows[:2],strict=True))
            check(0<weight<1 and n*w>m*v)
            counts["negative_mixtures"] += 1
    print(json.dumps({"sets":len(panel),"counts":counts,"max_block_length":peak,
                      "counterexample":sweep_example()},sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
