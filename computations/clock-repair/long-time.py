"""Optional timing experiment. Requires SciPy. The reader needs only Python."""
from pathlib import Path
import json
import runpy
import time

ROOT = Path(__file__).resolve().parent
study = runpy.run_path(str(ROOT/"lp-time.py"))
alg = runpy.run_path(str(ROOT/"long-solve.py"))
cases = runpy.run_path(str(ROOT/"long-cases.py"))["cases"]
need = study["need"]


def call(i, args):
    if i == 3:
        return study["evaluate"](1, args), None
    log = []
    cert = alg["solve"](("pair", "group", "both")[i], *args, log)
    study["verify"](*args, cert)
    return ("permanent" if cert[0] is None else "optimal", cert), len(log)


def measure(idx, args):
    answers, times, steps = [[] for _ in range(4)], [[] for _ in range(4)], [[] for _ in range(4)]
    for j in range(-1, 4):
        for k in range(4):
            i = k if j < 0 else (idx+j+k) % 4
            begin = time.process_time_ns()
            result, count = call(i, args)
            elapsed = time.process_time_ns()-begin
            if i == 0 and j == -1:
                first = result
            study["agree"](result, first)
            if j >= 0:
                times[i].append(elapsed)
            answers[i].append(study["encode"](result))
            steps[i].append(count)
    return dict(ns=times, answers=answers, steps=steps)


if __name__ == "__main__":
    for idx, (family, n, j, *args) in enumerate(cases()):
        print(json.dumps(dict(family=family, n=n, j=j, **measure(idx, args))), flush=True)
