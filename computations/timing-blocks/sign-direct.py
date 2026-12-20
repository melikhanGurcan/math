"""Replay all recorded sign tests with independent backward minima. Requires NumPy."""
import json
from fractions import Fraction as Q
from pathlib import Path
import numpy as np


def check(condition):
    if not condition:
        raise ValueError("Sign certificate mismatch")


def read(name):
    return json.loads(Path(__file__).with_name(name+".json").read_text(encoding="utf8"))


def decode(cells, data, grid):
    keys = [-500] + sorted(map(int, cells["changes"]))
    check(keys[-1] == 500 and keys[0] < keys[1] and 0 in keys)
    labels = [list(cells["first"])]
    for x in keys[1:]:
        row = labels[-1].copy()
        for p, y in cells["changes"][str(x)]:
            row[p] = y
        labels.append(row)
    for idx, x in enumerate(keys):
        if x % 100 == 0 and str(x//100) in data["labels"]:
            check("".join(labels[idx]) == data["labels"][str(x//100)])
    if grid:
        grid_keys = list(range(-500,501,100))
        labels = [labels[np.searchsorted(keys,x,side="right")-1] for x in grid_keys]
        keys = grid_keys
    return keys, np.asarray(labels)


def backward(labels, z, ranges, form):
    a, b, c, d = form
    h, n = labels.shape
    check(16*n*sum(map(abs,form)) < 2**63)
    e = (labels=="O")*(a+c*z) + (labels=="S")*(b+d*z)
    f = np.empty((h,n+1),dtype=np.int64)
    f[:,0] = 0
    np.cumsum(e,axis=1,out=f[:,1:])
    g = f[:,n,None]-f
    answer = None
    for j, (lo,hi) in enumerate(ranges):
        p = np.min(f[lo:hi],axis=0)-f[j]
        r = f[j]+np.min(g[lo:hi],axis=0)
        best = p[:-1]+np.minimum.accumulate(r[:0:-1])[::-1]
        t = int(np.argmin(best))
        u = n-int(np.argmin(r[:t:-1]))
        i = lo+int(np.argmin(f[lo:hi,t]))
        k = lo+int(np.argmin(g[lo:hi,u]))
        item = (int(best[t]),t,-u,i,j,k)
        if answer is None or item < answer:
            answer = item
    value,t,neg,i,j,k = answer
    return [value,t,-neg,i,j,k]


def means(y,z):
    parts = [z[y==s] for s in "OS"]
    check(all(len(x) for x in parts))
    return [Q(int(sum(x)),len(x)) for x in parts]


def replay(record, data, cells, setting, quota, prior):
    grid = setting == "grid2000"
    budget = 100 if setting == "continuous100" else 2000
    keys, labels = decode(cells,data,grid)
    z = np.array([{"-":-1,"0":0,"+":1}[x] for x in data["scores"][quota]],dtype=np.int64)
    l,r = means(labels[keys.index(0)],z)
    check(l-r == Q(record["nominal"]) > 0)
    centre = (l+r)/2
    check(centre == Q(record["centre"]))
    upper = keys if grid else keys[1:]+keys[-1:]
    ranges = []
    for x,y in zip(keys,upper):
        # Distinct continuous cells omit the smaller right endpoint.
        allowed = [i for i,(s,t) in enumerate(zip(keys,upper))
                   if max(x-t,s-y,0) < budget or (grid and max(x-t,s-y)==budget)]
        check(allowed == list(range(min(allowed),max(allowed)+1)))
        ranges.append((min(allowed),max(allowed)+1))
    it = iter(record["forms"])
    check(len(record["forms"]) == 8)
    def solve(form):
        f, result = next(it)
        check(f == form and result == backward(labels,z,ranges,form))
        return result[0]
    a,b = solve([1,0,0,0]), -solve([-1,0,0,0])
    c,d = solve([0,1,0,0]), -solve([0,-1,0,0])
    check(min(a,c)>0)
    p,q = centre.numerator, centre.denominator
    separate = min(solve([-p,0,q,0]),solve([0,p,0,-q]))>0
    delta = min(Q(solve([-p*d,p*a,q*d,-q*a]),q*d),
                Q(solve([-p*c,p*b,q*c,-q*b]),q*c))
    check(delta==Q(record["line_minimum"]) and separate is record["separate"])
    val,(t,u,i,j,k),xyz = record["observed"]
    check(0<=t<u<=len(z) and len(xyz)==3 and all(type(t) is int for t in xyz))
    check(abs(xyz[0]-xyz[1])+abs(xyz[2]-xyz[1])<=4*budget)
    for x,idx in zip(xyz,[i,j,k]):
        check(0<=idx<len(keys) and (x==4*keys[idx] or 4*keys[idx]<x<4*upper[idx]))
    obs = np.concatenate((labels[i,:t],labels[j,t:u],labels[k,u:]))
    o,s = means(obs,z)
    check(o-s==Q(val))
    lower = delta/b if delta>0 else None
    check(record["margin"]==(str(lower) if lower is not None else None))
    if lower is not None:
        check(lower<=o-s and record["status"]=="uniform")
    else:
        check(o<s and record["status"]=="both signs")
    for dom,key in (("continuous",200),("grid",4000)):
        if setting=="continuous2000" or (grid==(dom=="grid")):
            rows = [t for t in prior[dom]["profiles"] if t[0]==key]
            check(len(rows)==1)
            old = Q(rows[0][3][0][0][0])
            check((old>0)==(lower is not None))
            if lower is not None:
                check(lower<=old)
            if grid==(dom=="grid") and key==2*budget:
                check(old<=o-s)
    return int(separate),int(lower is not None)


def all_centres():
    """Even the best centre can miss a positive contrast with two changes."""
    rows = ["O"*4+"S"*4+tail*6 for tail in ("SX","XO")]
    z = np.array([1]*4+[-1]*4+[1,-1]*6,dtype=np.int64)
    all_values = []
    for x in rows:
        for y in rows:
            for w in rows:
                for t in range(len(z)):
                    for u in range(t+1,len(z)+1):
                        row = x[:t]+y[t:u]+w[u:]
                        n, m = row.count("O"), row.count("S")
                        p, q = m-4, n-4
                        a,b = means(np.array(list(row)),z)
                        check(p+q<=7 and a-b==Q(2*(16-p*q),n*m))
                        all_values.append(a-b)
    check(min(all_values)==Q(1,7))
    for row,ratio,coefficients in zip(rows,[Q(5,2),Q(2,5)],[(-1,21),(Q(-2,5),Q(-42,5))]):
        a,b = means(np.array(list(row)),z)
        n,m = row.count("O"), row.count("S")
        check((n*a-ratio*m*b,ratio*m-n)==coefficients)
    print("centre obstruction",len(all_values),"minimum",min(all_values))


def main():
    all_centres()
    full, short, data, cells, old = map(read,("sign-full","sign","features","cells","double-full"))
    check(full["synthetic"]==short["synthetic"])
    groups = {"single":{"ES2011a"},"earlier":{"ES2006a","ES2008a","IS1004a","IS1005a","TS3007a","TS3008a"}}
    for setting in ("continuous2000","continuous100","grid2000"):
        a,b,n = 0,0,0
        for group, names in groups.items():
            check(set(full[group])==names)
            for name in sorted(names):
                for q in ("10","8"):
                    rec = full[group][name][q][setting]
                    if setting=="grid2000":
                        check(short[group][name][q]=={setting:rec})
                    x,y = replay(rec,data[name],cells[name],setting,q,old[group][name][q])
                    a,b,n = a+x,b+y,n+1
        print(setting,"separate",a,"uniform",b,"both signs",n-b,"minima",8*n)


if __name__=="__main__":
    main()
