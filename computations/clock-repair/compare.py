"""Verify the measurements against their exact inputs and recompute the table."""
import json
from pathlib import Path
import runpy
from statistics import median
from math import comb

here = Path(__file__).resolve().parent
source = runpy.run_path(str(here/"measure.py"))
base, pivot = source["base"], source["pivot"]
need = base["need"]


def summary():
    lines = (here/"readings.jsonl").read_text().splitlines()
    measurements = {}
    for (n, j, rows), line in zip(source["cases"](),lines,strict=True):
        entry = json.loads(line)
        need((n, j) == (entry["n"], entry["case"]))
        trace = []
        cert = pivot(rows,-16,16,trace)
        base["verify"](rows,-16,16,cert)
        need(str(cert[0]) == entry["radius"])
        need(entry["ratios_tested"] == sum(x[1] for x in trace))
        need(entry["pivot_batches"] == sum(bool(x[0]) for x in trace))
        ns = entry["ns"]
        need(len(ns) == 2 and all(len(x) == 5 and all(type(k) is int and k>0 for k in x) for x in ns))
        need([median(x) for x in ns] == entry["medians"])
        measurements.setdefault(n, []).append(entry)
    results = []
    for n, group in measurements.items():
        times = [x["medians"] for x in group]
        new = sum(x["ratios_tested"] for x in group)
        old = len(group)*(n*n+2*comb(n,3))
        results.append(dict(n=n, runs=len(times),
                            full_ns=median(t[0] for t in times),
                            pivot_ns=median(t[1] for t in times),
                            wins=sum(b<a for a,b in times), ties=sum(a==b for a,b in times),
                            full_tests=old, pivot_tests=new,
                            max_pivots=max(x["pivot_batches"] for x in group)))
    return results


if __name__ == "__main__":
    print(json.dumps(summary(),indent=2))
