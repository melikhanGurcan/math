"""Verify every stored witness and summarize the exploratory endpoint study."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from statistics import median
import runpy
import json
import sys

HERE = Path(__file__).resolve().parent
cases = runpy.run_path(str(HERE/"edge-cases.py"))["cases"]
edge = runpy.run_path(str(HERE/"fast-edges.py"))
report = runpy.run_path(str(HERE/"lp-summary.py"))
need = report["need"]


def paired(times,i,j):
    return [sum(t[i]<t[j] for t in times),sum(t[i]==t[j] for t in times),
            sum(t[i]>t[j] for t in times)]


def check_endpoints(args):
    rows,left,right = args
    trace = []
    r,key = edge["advance"](*args,trace)
    best = 0
    for a,_,s,w in rows:
        for _,b,z,v in rows:
            d = min(a-b+(s-z)*left,a-b+(s-z)*right)
            if d > (w+v)*best:
                if not w+v:
                    need(r is None)
                    return trace
                best = Q(d,w+v)
    need(best == r)
    return trace


def run(path):
    logs = [json.loads(line,object_pairs_hook=report["unique"])
            for line in path.read_text().splitlines()]
    groups, missing, totals = defaultdict(list), [], Counter()
    steps = []
    for case, item in zip(cases(),logs,strict=True):
        family,n,j,*args = case
        need(set(item)=={"family","n","j","ns","answers","steps","fallback","reference"})
        need((family,n,j)==(item["family"],item["n"],item["j"]))
        series,answers = item["ns"],item["answers"]
        need(len(series)==len(answers)==4 and all(len(part)==5 for part in answers))
        need(all(len(a)==4 and all(type(t) is int and t>0 for t in a) for a in series))
        trace = check_endpoints(args)
        step = len(trace)-trace.count(None)
        need(step == item["steps"] and (None in trace) is item["fallback"])
        steps.append(step)
        totals["fallbacks"] += int(item["fallback"])
        ref = report["decode"](args,item["reference"])
        need(ref is not None)
        complete = True
        for i,part in enumerate(answers):
            for a in part:
                cert = report["decode"](args,a)
                if cert is None:
                    need(i==3)
                    complete = False
                else:
                    need(cert[0] == ref[0])
        group = groups[family,n]
        if complete:
            group.append(tuple(median(a) for a in series))
        else:
            missing.append([family,n,j])
    cells = []
    for (family,n),times in groups.items():
        cells.append(dict(family=family,n=n,complete=len(times),
                          medians_ns=list(map(median,zip(*times))),
                          fast_vs_lp=paired(times,1,3),
                          centre_vs_lp=paired(times,2,3),
                          fast_vs_original=paired(times,1,0)))
    return dict(cases=len(logs),incomplete=missing,total_steps=sum(steps),
                max_steps=max(steps),fallbacks=totals["fallbacks"],cells=cells)


if __name__ == "__main__":
    need(len(sys.argv)<=2)
    path = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"edge-readings.jsonl"
    print(json.dumps(run(path), indent=2))
