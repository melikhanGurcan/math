"""Exact endpoint prepass. Uses no numerical tolerance."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE/"check.py"))
need = base["need"]


def worst(order, rows, left, right, r):
    """Return a maximally violated endpoint key, or None when feasible.

    For earlier i and current j, test lower i against upper j at right.
    Test lower j against upper i at left. Include i = j and equal slopes.
    Multiply residuals by the common positive denominator of r.
    """
    p, q = r.numerator, r.denominator
    best, key = 0, None
    top = bottom = None
    for j in order:
        a,b,s,w = rows[j]
        a0,b0 = q*a-p*w,q*b+p*w
        u,v = a0+q*s*right,b0+q*s*left
        if top is None or u > top:
            top, high = u,j
        if bottom is None or v < bottom:
            bottom, low = v,j
        d = top-b0-q*s*right
        if d > best:
            best,key = d,("edge",high,j)
        d = a0+q*s*left-bottom
        if d > best:
            best,key = d,("edge",j,low)
    return key


def advance(rows, left, right, trace=None):
    base["data"](rows,left,right)
    order = sorted(range(len(rows)),key=lambda i:rows[i][2])
    r, key, rate = 0, ("zero",), None
    for _ in order:
        active = worst(order,rows,left,right,r)
        if active is None:
            return r,key
        d,t = base["line"](rows,left,right,active)
        need(d>t*r and (rate is None or t<rate))
        if trace is not None:
            trace.append((active,r,d,t))
        if not t:
            return None,active
        r,key,rate = Q(d,t),active,t
    if worst(order,rows,left,right,r) is not None:
        if trace is not None:
            trace.append(None)
        for i in order:
            for j in order:
                active = ("edge",i,j)
                d,t = base["line"](rows,left,right,active)
                if d>t*r:
                    if not t:
                        return None,active
                    r,key = Q(d,t),active
    return r,key


def solve(method, rows, left, right):
    r,key = advance(rows,left,right)
    if r is None:
        return None,None,None,key
    if r == 0:
        return method(rows,left,right)
    shifted = [(a-w*r,b+w*r,s,w) for a,b,s,w in rows]
    extra,x,y,other = method(shifted,left,right)
    if extra is None:
        return None,None,None,other
    return r+extra,x,y,(key if extra == 0 else other)
