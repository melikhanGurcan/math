"""Local exchange budgets and one change of annotation offset. Python 3.11+."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
initial = runpy.run_path(str(HERE / 'check.py'))
require = initial["require"]
tally = initial["tally"]


def contrast(labels, scores):
    n, m, z, w = tally(labels, scores)
    return Fraction(m*z-n*w, n*m) if n*m else None


def exchange(labels, scores):
    n, m, z, w = tally(labels, scores)
    if n*m == 0:
        return None, None
    need = max(0, (m*z - n*w + m + n - 1) // (m+n))
    if not need:
        return (0, 0, 0), (0, 0, 0)
    types = {("O", 1): 0, ("O", 0): 1, ("S", -1): 2, ("S", 0): 3}
    events = [types.get(pair, 4) for pair in zip(labels, scores, strict=True)]

    def budget(a, b):
        return max((need + 1) // 2, need - min(a, b))

    def scan(limit):
        row = [0] * 5
        left = 0
        answer = None
        for right, item in enumerate(events):
            row[item] += 1
            while True:
                a, u, b, v, _ = row
                cost = budget(a, b)
                if cost > limit or min(a, b+v) + min(b, a+u) < need:
                    break
                candidate = (right - left + 1, cost, left)
                if answer is None or candidate < answer:
                    answer = candidate
                row[events[left]] -= 1
                left += 1
        require(answer is not None)
        return answer

    # The whole recording can always exchange enough to reverse the order.
    least = budget(events.count(0), events.count(2))
    span, moves, start = scan(least)
    require(moves == least)
    return (moves, span, start), scan(min(n, m))


def confirm(labels, scores, length, count, start):
    # Construct witnesses by sorting. Make no score edits.
    eligible = range(start, start + length)
    first = sorted((i for i in eligible if labels[i] == "O"), key=lambda i: -scores[i])
    second = sorted((i for i in eligible if labels[i] == "S"), key=lambda i: scores[i])
    require(min(len(first), len(second)) >= count)
    trial = list(labels)
    for a, b in zip(first[:count], second[:count], strict=True):
        trial[a], trial[b] = trial[b], trial[a]
    require(contrast(trial, scores) <= 0)
    if count:
        trial[first[count-1]], trial[second[count-1]] = "O", "S"
        require(contrast(trial, scores) > 0)


def jump(cells, scores):
    """Exact minimum. Skip split/offset triples identical to the previous split."""
    keys = sorted(cells)
    prefix = {k: (0, 0, 0, 0) for k in keys}
    suffix = {k: tally(cells[k], scores) for k in keys}
    undefined = False
    optimum = None
    numerator, denominator = 3, 1
    comparisons = 0

    def visit(split, heads, tails):
        nonlocal numerator, denominator, optimum, undefined, comparisons
        comparisons += len(heads) * len(tails)
        for (a, b, c, d), s in heads.items():
            for (e, f, g, h), t in tails.items():
                n, m = a + e, b + f
                den = n*m
                if not den:
                    undefined = True
                    continue
                num = m*(c+g) - n*(d+h)
                left = num * denominator
                right = numerator * den
                if left < right or (left == right and (split, s, t) < optimum):
                    numerator, denominator, optimum = num, den, (split, s, t)

    visit(0, {(0, 0, 0, 0): keys[0]}, {suffix[t]: t for t in reversed(keys)})
    for i, score in enumerate(scores):
        heads, tails = {}, {}
        for k in keys:
            x = cells[k][i]
            a, b, c, d = prefix[k]
            e, f, g, h = suffix[k]
            if x == 'O':
                prefix[k] = (a+1, b, c+score, d)
                suffix[k] = (e-1, f, g-score, h)
            elif x == 'S':
                prefix[k] = (a, b+1, c, d+score)
                suffix[k] = (e, f-1, g, h-score)
            # In each current label group, retain the first offset per table.
            heads.setdefault(x, {}).setdefault(prefix[k], k)
            tails.setdefault(x, {}).setdefault(suffix[k], k)
        for u in heads:
            for v in tails:
                if u != v:
                    visit(i+1, heads[u], tails[v])
    if optimum is None:
        return None, undefined, comparisons
    point = Fraction(numerator, denominator)
    cut, d, e = optimum
    require(contrast(cells[d][:cut] + cells[e][cut:], scores) == point)
    return (point, cut, d, e), undefined, comparisons


def swaps_by_enumeration(labels, scores):
    if contrast(labels, scores) is None:
        return None, None
    first, second = [], []
    for k in range(len(scores)//2+1):
        for a in combinations([i for i, x in enumerate(labels) if x == 'O'], k):
            for b in combinations([i for i, x in enumerate(labels) if x == 'S'], k):
                trial = list(labels)
                for i, j in zip(a, b, strict=True):
                    trial[i], trial[j] = trial[j], trial[i]
                if contrast(trial, scores) <= 0:
                    left = min(a+b) if k else 0
                    size = max(a+b)-left+1 if k else 0
                    first.append((k, size, left))
                    second.append((size, k, left))
    return min(first), min(second)


def test():
    alphabet = list(product('OS', (-1, 0, 1))) + [('X', 0)]
    cases = 0
    for size in range(1, 6):
        for samples in product(alphabet, repeat=size):
            labels, scores = zip(*samples)
            require(exchange(labels, scores) == swaps_by_enumeration(labels, scores))
            cases += 1
    jumps = 0
    # All ordered pairs of lookup strings and all score strings, length <= 3.
    for size in range(1, 4):
        for samples in product(product('OSX', 'OSX', (-1, 0, 1)), repeat=size):
            a, b, scores = zip(*samples)
            cells = {-1: a, 1: b}
            vals = [(contrast(cells[s][:cut] + cells[t][cut:], scores), cut, s, t)
                    for cut in range(size+1) for s in cells for t in cells]
            defined = [v for v in vals if v[0] is not None]
            obs, missing, _ = jump(cells, scores)
            require(obs == min(defined, default=None) and missing == (len(defined) < len(vals)))
            jumps += 1
    return dict(exchanges=cases, splits=jumps)


def analyse(rec, table, quota):
    cells = initial["decode"](rec, table)
    scores = ["-0+".index(x) - 1 for x in rec["scores"][quota]]
    moves, spans, constants = [], [], []
    for d, text in cells.items():
        a, b = exchange(text, scores)
        if a is None:
            continue
        moves.append((*a, d))
        spans.append((*b, d))
        constants.append((contrast(text, scores), d))
        confirm(text, scores, a[1], a[0], a[2])
        confirm(text, scores, *b)
    zero = exchange(rec["labels"]["0"], scores)
    best, missing, checked = jump(cells, scores)
    require(best[0] <= min(constants)[0])
    return dict(zero=dict(swaps_first=zero[0], span_first=zero[1]),
                continuous=dict(swaps_first=min(moves), span_first=min(spans),
                                minimum=min(constants), undefined=len(moves) < len(cells)),
                jump=dict(minimum=best, undefined=missing, checked=checked,
                          full=(len(scores)+1)*len(cells)**2))


def main():
    require(sha256((HERE / "retry.md").read_bytes()).hexdigest() ==
            "ce0d74a90022ee0b9b4b035cac94ee61d25fa9105dcf5c9db3ec8960b1e003a0")
    records = json.loads((HERE / "features.json").read_text())
    tables = json.loads((HERE / "cells.json").read_text())
    out = {"tests": test()}
    for panel, names in (("single", initial["NEW"]), ("earlier", initial["OLD"])):
        out[panel] = {name: {q: analyse(records[name], tables[name], q) for q in ("10", "8")}
                      for name in names}
    print(json.dumps(out, sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()
