"""Check all offset combinations by direct tables, using NumPy and exact integer products."""
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
p = Path(__file__).resolve().parent


def check(x):
    if not x:
        raise ValueError('reference check failed')


def windows(labels, scores, length, gain, budget):
    # Seek a gain using first as many double swaps as possible, then singles.
    if not length:
        return (0, 0) if gain <= 0 else None
    if length < 0:
        return None
    def count(label, x):
        c = np.r_[0, np.cumsum((labels == label) & (scores == x))]
        return c[length:] - c[:-length]
    a, b, u, v = count('O', 1), count('S', -1), count('O', 0), count('S', 0)
    double = np.minimum(a, b)
    single = np.minimum(a-double, v) + np.minimum(b-double, u)
    take = np.minimum(double, (gain+1)//2)
    extra = np.maximum(0, gain-2*take)
    valid = (extra <= single) & (take+extra <= budget)
    if not valid.any():
        return None
    i = int(np.argmin(np.where(valid, take+extra, len(labels)+1)))
    return int(take[i]+extra[i]), i


def find(labels, scores, limit):
    n = int(np.count_nonzero(labels == 'O'))
    m = int(np.count_nonzero(labels == 'S'))
    z = int(scores[labels == 'O'].sum())
    w = int(scores[labels == 'S'].sum())
    gain = max(0, -((n*w-m*z)//(n+m)))
    low, high = -1, len(labels)
    if windows(labels, scores, high, gain, limit) is None:
        return None
    while high-low > 1:
        mid = (low+high)//2
        if windows(labels, scores, mid, gain, limit) is not None:
            high = mid
        else:
            low = mid
    return (high, *windows(labels, scores, high, gain, limit))


def both(labels, scores):
    n = len(scores)
    s, k, pos = find(labels, scores, n)
    low, high = -1, k
    while high-low > 1:
        mid = (low+high)//2
        if find(labels, scores, mid) is not None:
            high = mid
        else:
            low = mid
    l, t, i = find(labels, scores, high)
    return (t,l,i), (s,k,pos)


def verify(record, cell, quota, expected):
    keys = sorted({-500} | {int(k) for k in cell["changes"]})
    table = np.empty((len(keys),record['seconds']),dtype='U1')
    table[0] = list(cell["first"])
    for i,d in enumerate(keys[1:], 1):
        table[i] = table[i-1]
        for j, category in cell["changes"][str(d)]:
            table[i,j] = category
    scores = np.array([{'-': -1, '0': 0, '+': 1}[c] for c in record['scores'][quota]],
                      dtype=np.int64)
    check(4*len(scores)**4 < 2**63)
    # Every sum uses at most N positions and has absolute value at most N.
    # A numerator has magnitude <= 2N^2, a denominator <= N^2.
    def pre(v):
        return np.pad(np.cumsum(v, axis=1), ((0,0),(1,0)))
    o, s = table == "O", table == "S"
    data = list(map(pre, (o, s, o*scores, s*scores)))
    numden, split, d, e = expected['jump']['minimum']
    target = Fraction(numden)
    check(abs(target.numerator) <= 2*len(scores)**2 and target.denominator <= len(scores)**2)
    cases = 0
    best = None
    for i in range(len(scores)+1):
        n, m, z, w = (a[:, i, None] + a[None, :, -1] - a[None, :, i] for a in data)
        check((n*m > 0).all())
        diff = (m*z-n*w)*target.denominator - (m*n)*target.numerator
        check(diff.min() >= 0)
        if diff.min() == 0 and best is None:
            a,b = np.unravel_index(diff.argmin(), diff.shape)
            best = [i, keys[a], keys[b]]
        cases += diff.size
    check(best == [split,d,e] and cases == expected['jump']['full'])
    first, second = [], []
    for j,d in enumerate(keys):
        b, c = both(table[j], scores)
        first.append((*b,d))
        second.append((*c,d))
    a, b = both(np.array(list(record['labels']['0'])), scores)
    check(list(a) == expected['zero']['swaps_first'])
    check(list(b) == expected['zero']['span_first'])
    check(list(min(first)) == expected['continuous']['swaps_first'])
    check(list(min(second)) == expected['continuous']['span_first'])
    return cases


def construction():
    # The changing track has two short marks per retained second. Times in ms.
    second = []
    for i, (lo, hi) in enumerate(((-20, 0), (0, 20), (-20, 0), (-20, 20))):
        for t in (i*1000+50, i*1000+150):
            second.append((t+lo, t+hi))

    def labels(d):
        answer = ""
        for i in range(4):
            count = 0
            for j in range(10):
                tick = i*1000 + 100*j + 50 + d
                if any(a <= tick < b for a, b in second):
                    count += 1
            # Another track covers every midpoint.
            answer += "O" if count >= 2 else "S" if not count else "X"
        return answer

    for step in range(-20, 21):
        check(labels(Fraction(step, 2)) == ("OSOO" if step < 0 else "SOSO"))

    def impulse(fail):
        x = np.zeros((10, 1600), dtype=np.int64)
        x[:, 800] = 1
        y = x.copy()
        if fail:
            y[-1, 800], y[-1, 809] = 0, 1
        lag = [int(np.argmax(np.correlate(b, a[10:-10], mode="valid")))-10
               for a, b in zip(x, y, strict=True)]
        return int(max(lag)-min(lag) <= 8)

    scores = [impulse(left)-impulse(right) for left, right in
              ((True,False), (True,False), (False,False), (False,True))]
    check(scores == [-1,-1,0,1])

    def contrast(row):
        def mean(letter):
            s = [z for x, z in zip(row, scores, strict=True) if x == letter]
            return Fraction(sum(s),len(s))
        return mean("O") - mean("S")

    a, b = labels(-1), labels(1)
    check([contrast(row) for row in (a,b,a[:1]+b[1:])] ==
          [1,Fraction(1,2),Fraction(-1,3)])
    print('synthetic reversal passed')


construction()
a,b,r = [json.loads((p/f).read_text()) for f in ('features.json','cells.json','robust.json')]
total = 0
for panel in ('single','earlier'):
    for name in r[panel]:
        for q in ('10','8'):
            number = verify(a[name],b[name],q,r[panel][name][q])
            print(panel,name,q,number,flush=True)
            total += number
print('total',total)
