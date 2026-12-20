"""Exact endpoint-anchor tests for a difference of means, using rational data."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import runpy
import sys

here = Path(__file__).resolve().parent
previous = runpy.run_path(str(here / "ratio-affine.py"))
reader = previous["direct"]["verify_pieces"]
encode = previous["encode"]
normal = previous["primitive"]


def require(ok):
    if not ok:
        raise ValueError("endpoint check failed")


def family(knots, c):
    rows = [(1, 1, c, c), (2, 1, 1, 0)]
    for t in knots:
        b = 1 / (2-t)**2
        rows.append((1, 1, (1+(t-1)**2)*b, b))
    return rows


def tangent(t):
    return (2*(1-t)/(2-t)**2, 1/(2-t)**2)


def construct(knots, c):
    # Only the first line may need a repair on the left.
    if c > 1:
        return None
    if not knots:
        only = [(Q(1), Q(2), (1, 0, 1, 0))]
        return only, only
    cuts = list(knots)
    a, b = tangent(cuts[0])
    if c > a+b:
        cuts.insert(0, Q(1))
    lines = list(map(tangent, cuts))
    switches = [(a-g)/(h-b) for (a,b),(g,h) in zip(lines,lines[1:])]
    bounds = [Q(1)] + switches + [Q(2)]
    affine = []
    for i,(t,(g,h)) in enumerate(zip(cuts,lines,strict=True)):
        l,u = bounds[i:i+2]
        require(l <= t < u and (t != l or t == 1))
        if t != l:
            affine.append((l,t,normal((g,h,1,0))))
        affine.append((t,u,normal((g,h,1,0))))
    fractional = [(l,u,(1,0,2,-1)) for l,u in zip([Q(1)]+list(knots),knots)]
    fractional.append(affine[-1])
    return affine, fractional


def explicit(pieces, rows):
    # Read the cleared quadratic directly from coefficients. The other
    # verifier reconstructs it from the two ends and the midpoint.
    cursor = Q(1)
    for l,u,(a,b,d,e) in pieces:
        require(l == cursor and l < u and min(d+l*e,d+u*e)>0)
        cursor = u
        for n,m,v,w in rows:
            A, B, C = m*b-w*e, v*e-w*d+m*a-n*b, v*d-n*a
            require(min(A*l*l+B*l+C,A*u*u+B*u+C,
                        A*l*u+B*(l+u)/2+C)>=0)
    require(cursor == 2)
    return len(pieces)


def repair(pieces, rows, k):
    # Try coarsening the prefix with either of its two lines. No threshold,
    # optimum or first-contact location is supplied to this operation.
    if not k:
        return [(Q(1),Q(2),(1,0,1,0))]
    left,right = pieces[:2]
    for f in (right[2],left[2]):
        merged = (left[0],right[1],f)
        # Check just this cell by adjoining the unchanged suffix.
        try:
            explicit([merged]+pieces[2:],rows)
        except ValueError:
            continue
        return [merged]+pieces[2:]
    return pieces


def check(knots, c, remodel=False):
    rows = family(knots,c)
    if remodel:
        rows = [tuple((j+2)*t for t in row) for j,row in enumerate(reversed(rows))]
        rows.extend((rows[0],rows[-1]))
    generated, pair = previous["cover"]({x:j for j,x in enumerate(rows)},Q(0),Q(1),Q(2))
    parts = construct(knots,c)
    if c>1:
        require(parts is None and generated is None and pair is not None)
        i,j,z = pair
        t = Q(z)
        n,m,v,w = ((1-t)*x+t*y for x,y in zip(rows[i],rows[j],strict=True))
        require(0<t<1 and v*m<w*n)
        return None
    require(pair is None)
    lengths = []
    for p in (*parts,generated):
        require(explicit(p,rows) == reader(encode(p),rows,Q(0)))
        lengths.append(len(p))
    k = len(knots)
    # Independently evaluate the threshold without using the tangent helper.
    more = bool(k and (1-c)*(2-knots[0])**2 < (knots[0]-1)**2)
    require(lengths[:2]==[max(1,2*k+int(more)),k+1] and lengths[2]>=lengths[0])
    span = (knots[0]-1)**2 / (1-c*(2-knots[0])**2) if k else Q(1)
    turn = int(c<0 and 1-c+2*c*span<0)
    require(len(generated)==2*k+1+turn and 0<=lengths[2]-lengths[0]<=1)
    shorter = repair(generated,rows,k)
    require(reader(encode(shorter),rows,Q(0))==lengths[0])
    return lengths


def cases(full):
    d = 10 if full else 6
    grid = [1+Q(i,d) for i in range(1,d)]
    for k in range(5):
        yield from combinations(grid,k)
    for k in ((1,2,3,5,8,16,32) if full else (1,2,5)):
        yield tuple(1+Q(i,10000) for i in range(1,k+1))
        yield tuple(2-Q(i,10000) for i in range(k,0,-1))


def negative():
    t = Q(4,3)
    knots = [t]
    threshold = Q(3,4)
    anchor = threshold + Q(1,1000000)
    rows = family(knots,anchor)
    a,f = construct(knots,anchor)
    old = construct(knots,threshold)[0]
    # A single unsplit tangent is nonnegative but fails a Bernstein coefficient.
    bad = [old, a[1:], a[:-1], [(Q(1),Q(2),(1,0,2,-1))],
           [a[0],(a[1][0],a[2][1],a[1][2])], [(Q(1),Q(2),(1,0,1,0))],
           [(Q(1),t,(1,0,3,-1)),f[-1]]]
    for candidate in bad:
        for method in (lambda: explicit(candidate,rows),
                       lambda: reader(encode(candidate),rows,Q(0))):
            try:
                method()
            except ValueError:
                continue
            raise ValueError("accepted a damaged proof")
    return len(bad)


def main():
    counts = Counter()
    stream = sha256()
    example = []
    full = sys.argv[1:]==["--full"]
    require(full or not sys.argv[1:])
    for index,knots in enumerate(cases(full)):
        counts["sets"] += 1
        cut = 1-((knots[0]-1)/(2-knots[0]))**2 if knots else Q(1)
        eps = min(Q(1,10**6), (1-cut)/2) if knots else Q(1,10**6)
        for c in sorted({cut-eps,cut,cut+eps,Q(0),Q(1),1+Q(1,10**6)}):
            values = check(knots,c)
            counts["tests"] += 1
            if index%13 == 0:
                other = check(knots,c,True)
                require((other is None)==(values is None))
                if values:
                    require(other[:2]==values[:2])
                counts["rescaled"] += 1
            if values is None:
                counts["pair_failure"] += 1
            else:
                counts["feasible"] += 1
                counts["at_threshold"] += int(c==cut)
                counts["extra_piece"] += int(c>cut)
                counts["generic_longer"] += int(values[2]>values[0])
            stream.update((str((tuple(map(str,knots)),str(c),values))+"\n").encode())
    for c in [Q(749999,10**6),Q(3,4),Q(750001,10**6),Q(1),Q(1000001,10**6)]:
        example.append([str(c),check([Q(4,3)],c)])
    # These further tests were selected after the first grid inspection.
    turns = Counter()
    for i in range(1,10):
        for c in range(-12,1):
            a,_,g = check([1+Q(i,10)],Q(c))
            turns[f"{a} to {g}"] += 1
    require(check([Q(19,10)],Q(-3))==[3,2,4])
    require(check([],Q(-3))==[1,1,2])
    print(json.dumps(dict(counts=counts,extra_scan=turns,reviewed_stream=stream.hexdigest(),
                          negative=negative(),example=example),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
