"""Independent profile verification by checking every triple. Requires NumPy."""
from fractions import Fraction
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent


def verify(ok):
    if not ok:
        raise ValueError("profile comparison failed")


def check(rec, table, quota, report):
    # Independent decoding and suffix sums.
    points = np.array(sorted([-500]+list(map(int, table['changes']))), dtype=np.int64)
    N, H = rec['seconds'], len(points)
    verify(N > 0 and 4*N**4 < 2**63)
    labels = np.empty((H, N), dtype='U1')
    labels[0, :] = list(table['first'])
    for i in range(1, H):
        labels[i] = labels[i-1]
        for j, x in table['changes'][str(points[i])]:
            labels[i, j] = x
    z = np.array([{'-':-1,'0':0,'+':1}[x] for x in rec['scores'][quota]], dtype=np.int64)
    o, s = labels == 'O', labels == 'S'
    data = [np.pad(np.cumsum(v, axis=1, dtype=np.int64), ((0,0),(1,0)))
            for v in (o, s, o*z, s*z)]
    verify(report["undefined_from"] is None)
    # Each upper endpoint before the last is open. The diagonal gets tag -1.
    hi = np.r_[points[1:], points[-1]]
    gaps = np.maximum(points[:, None] - hi[None, :], points[None, :] - hi[:, None])
    np.fill_diagonal(gaps, -1)
    steps = report["steps"]
    tags = [r[0] for r in steps]
    verify(tags[0] == -1 and tags == sorted(set(tags)))
    opts = []
    for g, f, cut, i, j in steps:
        verify(0 <= i < H and 0 <= j < H and 0 <= cut <= N and gaps[i, j] == g)
        row = np.r_[labels[i, :cut], labels[j, cut:]]
        a = z[row == "O"].tolist()
        b = z[row == "S"].tolist()
        exact = Fraction(sum(a),len(a)) - Fraction(sum(b),len(b))
        verify(str(exact) == f)
        item = (exact, max(g, 0), cut, i, j)
        verify(not opts or item < opts[-1])
        opts.append(item)
    k = np.searchsorted(tags, gaps, side="right")-1
    num = np.array([a[0].numerator for a in opts], dtype=np.int64)[k]
    den = np.array([a[0].denominator for a in opts], dtype=np.int64)[k]
    # At the first budget class admitting a candidate its infimum is
    # >= the claimed best infimum. Only equal infima require a tie check.
    tied = np.maximum(gaps, 0) == np.maximum(0, np.array(tags)[k])
    cut, left, right = [np.array([o[l] for o in opts])[k] for l in (2, 3, 4)]
    earlier_pair = np.arange(H*H).reshape(H,H) < H*left+right
    for t in range(N+1):
        n, m, v, w = (d[:, t, None] + (d[:, -1]-d[:, t])[None, :] for d in data)
        verify((n*m>0).all())
        error = (m*v-n*w)*den - m*n*num
        verify(error.min() >= 0)
        verify(not ((error == 0) & tied & ((t < cut) | ((t == cut) & earlier_pair))).any())
    return (N+1)*H*H


if __name__ == "__main__":
    read = lambda f: json.loads((HERE/f).read_text())
    src, cells, out = map(read, ('features.json','cells.json','bounded.json'))
    total = 0
    for name in sorted(src):
        panel = 'single' if name == 'ES2011a' else 'earlier'
        for quota in ('10','8'):
            count = check(src[name], cells[name], quota, out[panel][name][quota])
            print(name,quota,count,flush=True)
            total += count
    print('triples', total)
