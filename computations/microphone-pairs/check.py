"""Exact paired contrasts, and a minimum label-swap diagnostic for each meeting."""
from fractions import Fraction as Q
from itertools import product
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLAN = "e8644d410f56e0ff4fe5109f67d2cb0fb3d3c4f40f8ddcd1c4f5fb3f073c1404"
IDS = ("ES2006a", "ES2008a", "IS1004a", "IS1005a", "TS3007a", "TS3008a")


def require(ok):
    if not ok:
        raise ValueError("invalid count or failed cross-check")


def collapse(rows, i):
    hist = [0] * 4
    for v, n in rows.items():
        require(type(n) is int and n > 0 and len(v) == 4 and set(v) <= set("01"))
        require(v[0] <= v[2] and v[1] <= v[3])
        hist[int(v[i:i+2], 2)] += n
    return hist


def contrast(o, s):
    return (o[2]-o[1])*sum(s) - (s[2]-s[1])*sum(o)


def moves(o, s):
    # Four-cell order 00, 01, 10, 11. Score is first bit minus second.
    n, m = sum(o), sum(s)
    a = [1]*o[2] + [0]*(o[0]+o[3]) + [-1]*o[1]
    b = [-1]*s[1] + [0]*(s[0]+s[3]) + [1]*s[2]
    d = contrast(o, s)
    if d <= 0:
        return 0
    gain = 0
    for t, (x, y) in enumerate(zip(a, b), 1):
        gain += x-y
        bound = min(t, o[2])-max(0, t+o[1]-n)+min(t, s[1])-max(0, t+s[2]-m)
        require(bound == gain)
        if (m+n)*gain >= d:
            return t
    raise ArithmeticError("a full exchange of the smaller class always suffices")


def tiny():
    # Compare the minimum against explicit subsets of both labelled classes.
    from itertools import combinations
    samples = []
    for n in range(1, 7):
        for a in range(n+1):
            for b in range(n-a+1):
                seq = [-1]*a+[1]*b+[0]*(n-a-b)
                sums = [set(map(sum, combinations(seq, t))) for t in range(n+1)]
                samples.append(([n-a-b, a, b, 0], sums))
    for o, p in samples:
        for s, q in samples:
            v = next(t for t, (a,b) in enumerate(zip(p,q))
                     if any((x-y)*(sum(o)+sum(s)) >= contrast(o,s) for x in a for y in b))
            require(v == moves(o,s))
    return len(samples)**2


def mean(numbers):
    return sum(numbers, Q(0))/len(numbers)


def main():
    require(hashlib.sha256((HERE/"plan.md").read_bytes()).hexdigest() == PLAN)
    data = json.loads((HERE/"features.json").read_bytes())
    require(sorted(data) == list(IDS))
    result = {}
    for quota, i in ((10,0), (8,2)):
        meetings = {}
        for key, rec in data.items():
            d = {k: collapse(rows, i) for k, rows in rec["counts"].items()}
            require(sorted(d) == ["other", "overlap", "solo"])
            require(sum(map(sum, d.values())) == rec["seconds"])
            o, s = d["overlap"], d["solo"]
            require(sum(s)*sum(o)>0)
            meetings[key] = dict(histograms=d, contrast=Q(contrast(o,s),sum(o)*sum(s)),
                                 swaps=moves(o,s))
        rooms = {r: mean([v["contrast"] for k,v in meetings.items() if k.startswith(r)])
                 for r in ("ES", "IS", "TS")}
        result[str(quota)] = dict(meetings=meetings, rooms=rooms, average=mean(list(rooms.values())))
    print(json.dumps(dict(quotas=result, small_checks=tiny(),
                          seconds=sum(v["seconds"] for v in data.values())),
                     default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
