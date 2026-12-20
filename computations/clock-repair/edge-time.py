"""Separate follow-up panel. Fresh measurements require SciPy."""
from pathlib import Path
from functools import partial
from fractions import Fraction as Q
from itertools import product
import json
import runpy
import time

ROOT = Path(__file__).resolve().parent
study = runpy.run_path(str(ROOT/"lp-time.py"))
generate = runpy.run_path(str(ROOT/"edge-cases.py"))["cases"]
edge = runpy.run_path(str(ROOT/"fast-edges.py"))
need, verify = study["need"], study["verify"]
pivot = study["batch"]
centre = runpy.run_path(str(ROOT/"centres.py"))["solve"]
methods = (pivot,partial(edge["solve"],pivot),partial(edge["solve"],centre))


def endpoint(args):
    rows,left,right = args
    trace = []
    value,key = edge["advance"](*args,trace)
    ref = 0
    for i,j in product(range(len(rows)),repeat=2):
        a,b,s,w = rows[i]
        c,d,u,v = rows[j]
        excess = a-d+min((s-u)*left,(s-u)*right)
        if excess>ref*(w+v):
            if not w+v:
                ref = None
                break
            ref = Q(excess,w+v)
    need(ref==value)
    return len(trace)-trace.count(None),None in trace


def call(i,args):
    if i == 3:
        return study["evaluate"](1,args)
    cert = methods[i](*args)
    verify(*args,cert)
    return "permanent" if cert[0] is None else "optimal", cert


def one(idx,args):
    steps,full = endpoint(args)
    ref = centre(*args)
    verify(*args,ref)
    ns = [[],[],[],[]]
    out = [[] for _ in ns]
    for j in range(-1,4):
        for k in range(4):
            i = k if j < 0 else (idx+j+k)%4
            start = time.process_time_ns()
            result = call(i,args)
            duration = time.process_time_ns()-start
            if j >= 0:
                ns[i].append(duration)
            study["agree"]((None,ref),result)
            out[i].append(study["encode"](result))
    return dict(ns=ns,answers=out,steps=steps,fallback=full,
                reference=study["encode"](("permanent" if ref[0] is None else "optimal",ref)))


if __name__ == "__main__":
    for idx,(family,n,j,*args) in enumerate(generate()):
        print(json.dumps(dict(family=family,n=n,j=j,**one(idx,args))),flush=True)
