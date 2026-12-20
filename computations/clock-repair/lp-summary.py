"""Validate exact answers and recompute the recorded LP comparison. No SciPy."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from statistics import median
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
panel = runpy.run_path(str(HERE / "lp-cases.py"))
reader = runpy.run_path(str(HERE / "check.py"))
need, verify = reader["need"], reader["verify"]


def decode(args, record):
    need(type(record) is list and record and type(record[0]) is str)
    if len(record) == 1:
        need(record[0] in {"unverified","wide"} or
             record[0] in {"no-proposal-"+str(n) for n in range(1,5)})
        return None
    need(len(record) == 5 and type(record[4]) is list)
    coords = [Q(v) if type(v) is str else None for v in record[1:4]]
    need(record[1:4] == [str(v) if v is not None else None for v in coords])
    cert = (*coords,tuple(record[4]))
    verify(*args, cert)
    need(record[0] == ("permanent" if cert[0] is None else "optimal"))
    return cert


def compare(args, runs):
    exact = None
    complete = True
    for method, trials in enumerate(runs):
        for t in trials:
            cert = decode(args, t)
            if cert is None:
                need(method == 1)
                complete = False
            elif exact is None:
                exact = cert
            else:
                need(cert[0] == exact[0])
    need(exact is not None)
    return complete, exact[0]


def unique(items):
    out = dict(items)
    need(len(out) == len(items))
    return out


def run(path):
    panel_rows = list(panel["cases"]())
    stairs = list(panel["stress"]())
    logs = [json.loads(line,object_pairs_hook=unique) for line in path.read_text().splitlines()]
    need(len(logs) == len(panel_rows)+len(stairs))
    failed, by_cell, totals, kinds = [],defaultdict(list),Counter(),Counter()
    for case, item in zip(panel_rows,logs[:len(panel_rows)],strict=True):
        fam,n,j,*args = case
        need(set(item) == {"family","n","j","ns","answers"})
        need((fam,n,j) == (item["family"],item["n"],item["j"]))
        timings,runs = item["ns"], item["answers"]
        need(len(timings) == len(runs) == 2 and all(len(t) == 6 for t in runs))
        need(all(len(t) == 5 and all(type(x) is int and x > 0 for x in t) for t in timings))
        complete, r = compare(args,runs)
        kinds["permanent" if r is None else "positive" if r else "zero"] += 1
        totals.update(t[0] for t in runs[1])
        cell = by_cell[fam,n]
        if not complete:
            failed.append([fam,n,j,[e[0] for e in runs[1]]])
        else:
            cell.append(tuple(map(median,timings)))
    cells = []
    for (family,n),times in by_cell.items():
        x,y = (median(t) for t in zip(*times)) if times else (None,None)
        cells.append(dict(family=family,n=n,complete=len(times),
                          pivot_ns=x,lp_ns=y,lp_wins=sum(a>b for a,b in times),
                          ties=sum(a==b for a,b in times),pivot_wins=sum(a<b for a,b in times)))
    stress = []
    for (m,*args), item in zip(stairs,logs[len(panel_rows):],strict=True):
        need(set(item) == {"steps","answers"} and item["steps"] == m and len(item["answers"]) == 2)
        complete,r = compare(args, [[x] for x in item["answers"]])
        need(r == m)
        stress.append([m,item["answers"][1][0]])
    return dict(cases=len(panel_rows),radii=dict(kinds),lp_status_including_warmup=dict(totals),
                cells=cells,incomplete=failed,stress=stress)


if __name__ == "__main__":
    need(len(sys.argv) <= 2)
    path = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"lp-readings.jsonl"
    print(json.dumps(run(path), indent=2))
