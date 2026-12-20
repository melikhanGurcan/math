"""Independent verification of the two-change winners. Python 3.11+, NumPy.
The only cut pruning here removes interior copies of unchanged label strings.
"""
from fractions import Fraction
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent


def need(cond):
    if not cond:
        raise ValueError("recorded winner or feasibility check failed")


def decode(feature, cells, real):
    pts = sorted([-500] + list(map(int, cells["changes"])))
    row = list(cells["first"])
    all_rows = [row.copy()]
    for x in pts[1:]:
        for t, label in cells["changes"][str(x)]:
            row[t] = label
        all_rows.append(row.copy())
    points = pts if real else list(range(-500, 501, 100))
    labels = np.array(all_rows)[np.searchsorted(pts, points, side="right")-1]
    lo = np.array(points, dtype=np.int64)*4
    hi = np.r_[lo[1:]-1, lo[-1]] if real else lo
    need(labels.shape[1] == feature["seconds"])
    return labels, lo, hi


def winner(s, vals, i, j, k, t, u, tag):
    row = np.r_[vals[i, :t], vals[j, t:u], vals[k, u:]]
    a, b = s[row == 'O'].tolist(), s[row == 'S'].tolist()
    need(a and b and str(Fraction(sum(a),len(a))-Fraction(sum(b),len(b))) == tag)


def check(rec, cells, quota, real, result):
    vals, lo, hi = decode(rec, cells, real)
    s = np.array([{'-':-1,'0':0,'+':1}[x] for x in rec["scores"][quota]], dtype=np.int64)
    h, n = vals.shape
    need(n == len(s) and 4*n**4 < 2**63)
    groups = [vals == 'O', vals == 'S']
    data = np.array([np.pad(np.cumsum(x, axis=1, dtype=np.int64), ((0,0),(1,0)))
                     for x in groups+[y*s for y in groups]])
    tags = np.array([0,2,320,322,400] if real else [4000,8000])
    dwell = np.array([1,60,300])
    reports = result['profiles']
    need([2*x[0] for x in reports] == tags.tolist())
    gr = np.empty((len(tags), len(dwell), 7), dtype=np.int64)
    sing = np.empty((len(tags), 5), dtype=np.int64)
    for r, (_, one, missing, rows) in enumerate(reports):
        need(not missing)
        val, t, i, j = one
        winner(s, vals, i, j, j, t, t, val)
        need(0 <= t <= n and max(lo[i]-hi[j], lo[j]-hi[i], 0) <= tags[r])
        z = Fraction(val)
        sing[r] = (z.numerator,z.denominator,t,i,j)
        for d, (entry, miss) in enumerate(rows):
            need(not miss)
            val, t, u, i, j, k, xyz = entry
            need(0 <= t <= u <= n and u-t >= dwell[d])
            need(all(lo[q] <= x <= hi[q] for q, x in zip((i,j,k),xyz,strict=True)))
            need(abs(xyz[0]-xyz[1])+abs(xyz[1]-xyz[2]) <= tags[r])
            winner(s, vals, i, j, k, t, u, val)
            z = Fraction(val)
            gr[r,d] = (z.numerator,z.denominator,t,-u,i,j,k)
    # A larger feasible set can only improve its winning tuple.
    def key(x):
        return (Fraction(int(x[0]),int(x[1])), *x[2:])
    for r in range(len(tags)):
        if r:
            need(key(sing[r]) <= key(sing[r-1]))
        for d in range(len(dwell)):
            if r:
                need(key(gr[r,d]) <= key(gr[r-1,d]))
            if d:
                need(key(gr[r,d-1]) <= key(gr[r,d]))

    def compare(terms, reference, ties):
        n0,m,z,w = terms
        need((n0*m > 0).all())
        err = (m*z-n0*w)*reference[:,1] - (n0*m)*reference[:,0]
        need((err >= 0).all())
        ix = np.flatnonzero(err == 0)
        for r, v in enumerate(ties):
            if ix.size == 0:
                break
            d = v[ix]-reference[ix,2+r]
            need((d >= 0).all())
            ix = ix[d == 0]

    total = 0
    for j in range(h):
        # At each endpoint of the middle cell, project to the nearest
        # points of the two outer cells. Keep the smaller cost.
        price = np.full((h,h), 10**6, dtype=np.int64)
        for y in (lo[j], hi[j]):
            dist = np.abs(np.clip(y, lo, hi)-y)
            price = np.minimum(price, dist[:,None]+dist[None,:])
        bins = np.searchsorted(tags, price)
        near = np.flatnonzero(bins[:,j] < len(tags))
        delta = data-data[:,j:j+1,:]
        ii, tt = np.nonzero(np.c_[np.ones(len(near),bool), vals[near] != vals[j]])
        kk, uu = np.nonzero(np.c_[vals[near] != vals[j], np.ones(len(near),bool)])
        ii, kk = near[ii], near[kk]
        left = delta[:,ii,tt] + data[:,j,-1,None]
        right = delta[:,kk,-1] - delta[:,kk,uu]
        compare(left,sing[bins[ii,j]],(tt,ii,np.full_like(tt,j)))
        for start in range(0,len(tt),64):
            sl = slice(start,start+64)
            a = bins[ii[sl,None],kk]
            b = np.searchsorted(dwell, uu-tt[sl,None], side="right")-1
            l,r = np.nonzero((b >= 0) & (a < len(tags)))
            total += len(l)
            upper = gr[a[l,r],b[l,r]]
            l += start
            compare(left[:,l]+right[:,r],upper,(tt[l],-uu[r],ii[l],np.full_like(l,j),kk[r]))
    return total


if __name__ == '__main__':
    features, cells, out = [json.loads((HERE/f).read_text())
                             for f in ('features.json','cells.json','double-full.json')]
    for domain in ('continuous','grid'):
        total = 0
        for name in sorted(features):
            p = 'single' if name == 'ES2011a' else 'earlier'
            for quota in ('10','8'):
                z = check(features[name], cells[name], quota, domain == 'continuous',
                          out[p][name][quota][domain])
                total += z
                print(domain,name,quota,z,flush=True)
        print(domain,'total',total,flush=True)
