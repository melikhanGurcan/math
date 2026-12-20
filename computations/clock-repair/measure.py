"""Generate the planned cases and compare the two Python implementations."""
import json
from pathlib import Path
import runpy
from random import Random
from statistics import median
import time

mod = runpy.run_path(str(Path(__file__).resolve().with_name("pivot.py")))
pivot, base = mod["solve"], mod["base"]


def cases():
    gen = Random(181209)
    for n in (4, 8, 16, 32, 64):
        for j in range(12):
            rows = []
            for i in range(n):
                y, h, w = gen.randint(-32,32), gen.randint(0,5), gen.randint(1,5)
                if j % 2 and i == n-1:
                    y += 80
                rows.append((y-h, y+h, i, w))
            gen.shuffle(rows)
            yield n, j, rows


def one(n, j, rows):
    args = rows, -16, 16
    methods = (base["solve"], pivot)
    verify = base["verify"]
    def call(i):
        answer = methods[i](*args)
        verify(*args, answer)
        return answer[0]
    exact = call(0)
    base["need"](call(1) == exact)
    readings = [[], []]
    for t in range(5):
        first = (j+t) % 2
        for i in (first, 1-first):
            begin = time.process_time_ns()
            value = call(i)
            elapsed = time.process_time_ns()-begin
            base["need"](value == exact)
            readings[i].append(elapsed)
    trace = []
    pivot(*args, trace)
    return dict(n=n, case=j, radius=str(exact), ns=readings,
                medians=[median(x) for x in readings],
                pivot_batches=sum(bool(x[0]) for x in trace),
                ratios_tested=sum(x[1] for x in trace))


if __name__ == "__main__":
    for case in cases():
        print(json.dumps(one(*case)), flush=True)
