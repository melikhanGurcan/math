"""Read all timing witnesses without SciPy. Optional fresh exact runs."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from statistics import median
import json
import runpy
import sys

ROOT = Path(__file__).resolve().parent
study = runpy.run_path(str(ROOT/"lp-summary.py"))
alg = runpy.run_path(str(ROOT/"long-solve.py"))
cases = runpy.run_path(str(ROOT/"long-cases.py"))["cases"]
need, verify = study["need"], study["verify"]
rules = ("pair", "group", "both")


def wins(rows, i, others):
    counts = [0, 0, 0]
    for row in rows:
        best = min(row[k] for k in others)
        counts[1 + (row[i] > best) - (row[i] < best)] += 1
    return counts


def describe(records):
    ns = [row[0] for row in records]
    joint = [row[0] for row in records if row[2]]
    steps = [row[1] for row in records]
    return dict(inputs=len(records), with_lp=len(joint),
                median_ns=[median(col) for col in zip(*joint)],
                steps=[sum(col) for col in zip(*steps)],
                both_vs_pair_group_best_ns=[wins(ns, 2, x) for x in ((0,), (1,), (0, 1))],
                both_vs_pair_group_best_steps=[wins(steps, 2, x) for x in ((0,), (1,), (0, 1))],
                vs_lp_ns=[wins(joint, i, (3,)) for i in range(3)])


def run(path, fresh=False):
    logs = [json.loads(line, object_pairs_hook=study["unique"])
            for line in path.read_text().splitlines()]
    group, allrows, missing = defaultdict(list), [], []
    for case, item in zip(cases(), logs, strict=True):
        family, n, j, *args = case
        need(set(item) == {"family", "n", "j", "ns", "answers", "steps"})
        need((family, n, j) == (item["family"], item["n"], item["j"]))
        ns, answers, steps = item["ns"], item["answers"], item["steps"]
        need(len(ns) == len(answers) == len(steps) == 4)
        need(all(len(a) == 4 and all(type(t) is int and t > 0 for t in a) for a in ns))
        complete = True
        for i in range(4):
            need(len(answers[i]) == len(steps[i]) == 5)
            for k, (answer, count) in enumerate(zip(answers[i], steps[i])):
                cert = study["decode"](args, answer)
                if i < 3:
                    need(type(count) is int and count >= 0 and count == steps[i][0])
                    need(cert is not None and answer == answers[i][0])
                else:
                    need(count is None)
                if i == k == 0:
                    value = cert[0]
                if cert is None:
                    complete = False
                    missing.append([family, n, j, k, answer])
                else:
                    need(value == cert[0])
            if fresh and i < 3:
                trace = []
                result = alg["solve"](rules[i], *args, trace)
                need(result == cert and len(trace) == count)
        entry = ([median(t) for t in ns], [t[0] for t in steps[:3]], complete)
        group[family, n].append(entry)
        allrows.append(entry)
    return dict(total=describe(allrows), missing=missing,
                groups={f"{f}/{n}": describe(g) for (f, n), g in group.items()})


def test():
    rows = [(-19, 55, 0, 5), (34, 98, 5, 5), (-97, -91, 6, 8),
            (61, 111, 7, 5), (-76, -24, 8, 4)]
    path = [Q(277, 26), Q(237, 22), Q(984, 91)]
    for rule, want in zip(rules, [path, [Q(604, 75), Q(984, 91)], path]):
        log = []
        result = alg["solve"](rule, rows, -300, 300, log)
        verify(rows, -300, 300, result)
        need([z[2] for z in log] == want)
    g = Random(205171)
    for _ in range(600):
        def pick():
            return Q(g.randint(-7, 7), g.randint(1, 4))
        rows = [(pick(), pick(), pick(), abs(pick())) for _ in range(g.randrange(9))]
        left, right = sorted((pick(), pick()))
        args = rows, left, right
        r = study["reader"]["eliminate"](*args)
        for rule in rules:
            result = alg["solve"](rule, *args)
            verify(*args, result)
            need(result[0] == r)
    for m in (1, 2, 3, 8, 16, 32, 64, 128):
        u = m*m*3**m
        merged = [(0, 0, 0, 0)]
        flipped = [(0, 0, -m-1, 0)]
        for j in range(1, m+1):
            b = 3**(m-j)
            merged.append((-(m+1)*u, -j*b, 1, b))
            flipped.insert(1, (j*j*b, (m+1)*u, -j, j*b))
        merged.append((0, 0, 2, 0))
        flipped.extend([(0, 0, 0, 0), (u, u, 1, u//m)])
        for rows, counts in ((merged, (m, 1, 1)), (flipped, (min(m, 2), m, min(m, 2)))):
            for rule, target in zip(rules, counts):
                log = []
                result = alg["solve"](rule, rows, -u, u, log)
                verify(rows, -u, u, result)
                need(result[0] == m and len(log) == target)


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--fresh"]))
    if sys.argv[1:]:
        test()
    print(json.dumps(run(ROOT/"long-readings.jsonl", bool(sys.argv[1:])), indent=2))
