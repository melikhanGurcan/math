"""Measure the planned panel. SciPy is needed for fresh runs only."""
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy
import sys
import time
import warnings

from scipy.optimize import linprog, OptimizeWarning

HERE = Path(__file__).resolve().parent
panel = runpy.run_path(str(HERE / "lp-cases.py"))
batch = runpy.run_path(str(HERE / "pivot.py"))["solve"]
reader = runpy.run_path(str(HERE / "check.py"))
need, verify = reader["need"], reader["verify"]


def proposal(rows, left, right):
    # Two inequalities per observation. The three columns are clock, time, radius.
    matrix, rhs = [], []
    for a, b, s, w in rows:
        matrix.extend(((s,-1,-w),(-s,1,-w)))
        rhs.extend((-a,b))
    with warnings.catch_warnings():
        # SciPy forwards this option to the underlying solver.
        warnings.filterwarnings("ignore", "Unrecognized options detected.*threads.*", OptimizeWarning)
        return linprog([0,0,1], matrix, rhs,
                       bounds=((left,right),(None,None),(0,None)), method="highs-ds",
                       options={"presolve":True, "threads":1})


def recover(rows, left, right, res, indices):
    # The marginal support proposes at most three observations. Use *original*
    # coefficients to reconstruct a rigorous lower bound from this subset.
    ids = sorted({indices[k//2] for k,v in enumerate(res.ineqlin.marginals) if v})
    if len(ids) > 3:
        return "wide", None
    small = [rows[i] for i in ids]
    r, key = 0, ("zero",)
    for tag, *local in reader["keys"](small):
        test = (tag, *(ids[i] for i in local))
        d,t = reader["line"](rows,left,right,test)
        if d > r*t:
            if t == 0:
                return "permanent", (None,None,None,test)
            r,key = Q(d,t),test
    # A bounded-denominator hint may fail. Only a full exact read counts.
    x = Q(float(res.x[0])).limit_denominator(10**6)
    if key[0] == "zero":
        y = max((a+s*x for a,_,s,_ in rows), default=0)
    else:
        a,b,s,w = rows[key[1]]
        y = b+s*x+w*r if key[0] == "upper" else a+s*x-w*r
    return "optimal", (r,x,y,key)


def lp(rows, left, right):
    reader["data"](rows,left,right)
    if not rows:
        return "optimal", (0,left,0,("zero",))
    res = proposal(rows,left,right)
    if res.success:
        return recover(rows,left,right,res,range(len(rows)))
    if res.status == 2:
        # Infeasible or rejected model. Only fixed rows can prevent
        # feasibility at every radius. A second LP supplies a candidate core.
        ids = [i for i,row in enumerate(rows) if row[3] == 0]
        if ids:
            aux = [(*rows[i][:3],1) for i in ids]
            trial = proposal(aux,left,right)
            if trial.success:
                status, cert = recover(rows,left,right,trial,ids)
                if status == "permanent":
                    return status,cert
    return "no-proposal-"+str(res.status),None


def evaluate(i, args):
    if i == 0:
        cert = batch(*args)
        status = "permanent" if cert[0] is None else "optimal"
    else:
        status,cert = lp(*args)
    if cert is not None:
        try:
            verify(*args,cert)
        except ValueError:
            if i == 0:
                raise
            return "unverified",None
    return status,cert


def encode(result):
    status, cert = result
    if cert is None:
        return [status]
    return [status, *[str(v) if v is not None else None for v in cert[:3]], list(cert[3])]


def agree(r, s):
    if r[1] is not None and s[1] is not None:
        need(r[1][0] == s[1][0])


def measure(index, args):
    warm = [evaluate(i,args) for i in range(2)]
    agree(*warm)
    times, results = [[],[]], [[encode(x)] for x in warm]
    for j in range(5):
        first = (index+j) % 2
        for i in (first,1-first):
            begin = time.process_time_ns()
            result = evaluate(i,args)
            elapsed = time.process_time_ns()-begin
            agree(result,warm[0])
            times[i].append(elapsed)
            results[i].append(encode(result))
    return {"ns":times,"answers":results}


def stress():
    for m,rows,left,right in panel["stress"]():
        results = [evaluate(i,(rows,left,right)) for i in range(2)]
        agree(*results)
        need(results[0][1][0] == m)
        yield {"steps":m, "answers":[encode(x) for x in results]}


if __name__ == "__main__":
    need(len(sys.argv) == 1)
    for idx, (family,n,j,*args) in enumerate(panel["cases"]()):
        print(json.dumps(dict(family=family,n=n,j=j,**measure(idx,args))), flush=True)
    for row in stress():
        print(json.dumps(row),flush=True)
