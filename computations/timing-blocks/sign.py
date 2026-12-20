"""Sufficient certificates for uniform contrasts. Standard library, Python 3.11+."""
from collections import deque
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
study = runpy.run_path(str(HERE / "double.py"))
base = study["base"]
tally, need, read = base["tally"], base["require"], study["read"]


def ranges(cells, budget):
    # Each row is a closed point or an interval containing its left endpoint.
    # With integer boundaries and budgets, quarter-ms trimming is exact here.
    lower = [4*a for a, b in cells]
    upper = [4*b-int(a < b) for a, b in cells]
    lo = hi = 0
    result = []
    for x, y in zip(lower, upper, strict=True):
        while upper[lo] < x-4*budget:
            lo += 1
        while hi < len(cells) and lower[hi] <= y+4*budget:
            hi += 1
        result.append((lo, hi))
    return result


def minima(values, windows):
    # Earliest index at a tie. Both endpoints are nondecreasing.
    if windows[0] == windows[-1]:
        i = min(range(len(values)), key=values.__getitem__)
        return [i]*len(values)
    seen, q, answer = 0, deque(), []
    for lo, hi in windows:
        while q and q[0] < lo:
            q.popleft()
        while seen < hi:
            x = values[seen]
            while q and values[q[-1]] > x:
                q.pop()
            q.append(seen)
            seen += 1
        answer.append(q[0])
    return answer


def cost(row, scores, form):
    a, b, c, d = form
    prices = {"O": (a-c,a,a+c), "S": (b-d,b,b+d), "X": (0,0,0)}
    return [prices[x][z+1] for x,z in zip(row, scores, strict=True)]


def sweep(rows, scores, windows, dwell, form):
    """Minimize one integral form. Both end pieces may be empty."""
    h, n = len(rows), len(scores)
    weights = [cost(row, scores, form) for row in rows]
    left = [0]*h
    through = [sum(row[:dwell]) for row in weights]
    right = [sum(row[dwell:]) for row in weights]
    kept = [None]*h
    win = None
    for t in range(n-dwell+1):
        u = t+dwell
        l, r = minima(left, windows), minima(right, windows)
        for j in range(h):
            i, k = l[j], r[j]
            new = (left[i]-left[j], t, i)
            if kept[j] is None or new < kept[j]:
                kept[j] = new
            z, first, pos = kept[j]
            item = (z+through[j]+right[k], first, -u, pos, j, k)
            if win is None or item < win:
                win = item
        if u < n:
            for j in range(h):
                left[j] += weights[j][t]
                through[j] += weights[j][u]
                right[j] -= weights[j][u]
    v, t, u, i, j, k = win
    return [v, t, -u, i, j, k]


def record(rows, scores, path):
    t,u,i,j,k = path
    return tally(rows[i][:t]+rows[j][t:u]+rows[k][u:],scores)


def dot(form, stats):
    return sum(a*b for a,b in zip(form, stats, strict=True))


def contrast(stats):
    n,m,v,w = stats
    return Q(v,n)-Q(w,m) if n*m else None


def evaluate(points, rows, scores, real, budget, dwell, controls=(), override=None):
    n = len(scores)
    need(len(points) == len(rows) > 0 and 0 in points)
    need(isinstance(budget, int) and budget >= 0 and 1 <= dwell <= n)
    need(all(isinstance(x,int) for x in points))
    need(set(scores) <= {-1,0,1} and
         all(len(s) == n and set(s) <= set("OSX") for s in rows))
    cells = study["intervals"](points, real)
    windows = ranges(cells, budget)
    nominal = tally(rows[points.index(0)], scores)
    nn, mm, vv, ww = nominal
    need(nn*mm > 0 and contrast(nominal) != 0)
    orient = 1 if contrast(nominal) > 0 else -1
    centre = (Q(vv,nn)+Q(ww,mm))/2
    if override is not None:
        centre = Q(override)
    seen = []
    forms = []
    def scan(form):
        answer = sweep(rows, scores, windows, dwell, form)
        p = answer[1:]
        stats = record(rows,scores,p)
        need(dot(form,stats) == answer[0])
        forms.append([list(form),answer])
        seen.append(p)
        return answer[0]
    a = scan((1,0,0,0))
    b = -scan((-1,0,0,0))
    c = scan((0,1,0,0))
    d = -scan((0,-1,0,0))
    if min(a,c) <= 0:
        return dict(status="undefined possible in enlargement", forms=forms)
    h, k = centre.numerator, centre.denominator
    x = (-orient*h, 0, orient*k, 0)
    y = (0, orient*h, 0, -orient*k)
    def endpoint(p,q):
        return Q(scan(tuple(q*u+p*v for u,v in zip(x,y,strict=True))),q*k)
    low, high = Q(scan(x),k), Q(scan(y),k)
    delta = min(endpoint(a,d), endpoint(b,c))
    fixed = min(low,high)>0
    need(not fixed or delta > 0)
    lower = delta/b if delta > 0 else None
    extremal = []
    # The cheap search only supplies possible counterexamples. Keep a
    # schedule only after checking its actual two-jump budget.
    for path in seen + [[0,n,i,i,i] for i in range(len(points))] + list(controls):
        t,u,i,j,l = path
        need(0 <= t <= u <= n and u-t >= dwell)
        price, offsets = study["explicit"](cells,real,i,j,l)
        if price <= 2*budget:
            value = contrast(record(rows,scores,path))
            need(value is not None and (lower is None or orient*value >= lower))
            extremal.append((orient*value,path,offsets))
    value, path, offsets = min(extremal)
    status = ("uniform" if lower is not None else "both signs" if value < 0
              else "zero attained" if value == 0 else "unresolved")
    return dict(nominal=str(contrast(nominal)), centre=str(centre), forms=forms,
                separate=fixed, line_minimum=str(delta),
                margin=str(lower) if lower is not None else None, status=status,
                observed=[str(orient*value),path,offsets])


def brute(points, rows, scores, real, budget, dwell, override=None):
    """Independent short enumeration, testing all ties and empty classes."""
    result = evaluate(points,rows,scores,real,budget,dwell,override=override)
    cells = study["intervals"](points,real)
    all_cases, feasible = [], []
    for i,j,k in product(range(len(points)),repeat=3):
        pair = lambda a,b: study["explicit"](cells,real,a,b,b)[0] <= 2*budget
        if not (pair(i,j) and pair(j,k)):
            continue
        joint = study["explicit"](cells,real,i,j,k)[0] <= 2*budget
        for t in range(len(scores)-dwell+1):
            for u in range(t+dwell,len(scores)+1):
                data = tally(rows[i][:t]+rows[j][t:u]+rows[k][u:],scores)
                all_cases.append((data,t,-u,i,j,k))
                if joint:
                    feasible.append(contrast(data))
    for form, answer in result["forms"]:
        v,t,nu,i,j,k = min((dot(form,x),*rest) for x,*rest in all_cases)
        need(answer == [v,t,-nu,i,j,k])
    if result.get('margin'):
        orient = 1 if Q(result["nominal"])>0 else -1
        need(all(x is not None and orient*x >= Q(result["margin"]) > 0 for x in feasible))
    if result["status"] == 'both signs':
        need(min(feasible)<0<max(feasible))
    return result, feasible


def synthetic():
    count = 0
    for a,b,c in product("OSX",repeat=3):
        for z in (-1,0,1):
            rows = [x+"OS" for x in (a,b,c)]
            scores = (z,1,-1)
            for real,budget in ((False,0),(True,1),(True,3)):
                brute([-2,0,3],rows,scores,real,budget,1+count%3)
                count += 1
    prior, values = brute([0,1],["OSSOS","SOSOO"],(-1,-1,-1,0,0),True,1,1)
    need(min(values) == Q(-1,6) and prior["status"] == 'both signs')
    # Two examples found by a separate small search, fixed here for replay.
    good, values = brute([0,1],["SSOOOS","SXXOSX"],(-1,0,0,0,-1,-1),True,1,1)
    need(min(values) == Q(1,6) and good["margin"] == "1/24" and
         good["forms"][4][1][0] == good["forms"][5][1][0] == 0)
    case = ([0,1],["SSOS","OSOO"],(0,0,1,0),True,1,1)
    weak, values = brute(*case)
    alt, others = brute(*case, override=0)
    need(values == others and min(values) == Q(1,3) and
         weak["line_minimum"] == "-1/3" and weak["status"] == "unresolved" and
         alt["margin"] == "1/3")
    empty, _ = brute([0,1],["OS","XX"],(1,-1),True,1,1)
    need(empty["status"] == "undefined possible in enlargement")
    return dict(exhaustive=count, reversal=prior, stronger=good,
                inconclusive=weak, alternate=alt, empty=empty)


def main():
    need(sys.argv[1:] in ([], ["--full"], ["--synthetic"]))
    need(sha256((HERE/"sign-plan.md").read_bytes()).hexdigest() ==
         'a73b1aac81baef93013d5f9ef84020c6ee3488a7d2c4ae2c8dc2393e13bab0da')
    full = sys.argv[1:] == ["--full"]
    output = {"synthetic": synthetic()}
    if sys.argv[1:] == ["--synthetic"]:
        print(json.dumps(output,indent=2))
        return
    f, table, earlier = map(read, ("features.json","cells.json","double-full.json"))
    for panel, names in (("single",base["NEW"]),("earlier",base["OLD"])):
        output[panel] = {}
        for name in names:
            labels = base["decode"](f[name], table[name])
            output[panel][name] = {}
            for q in ("10","8"):
                scores = ['-0+'.index(t)-1 for t in f[name]["scores"][q]]
                result = {}
                output[panel][name][q] = result
                for domain,B in ([("grid",2000),("continuous",2000),("continuous",100)]
                                 if full else [("grid",2000)]):
                    real = domain == "continuous"
                    pts = sorted(labels) if real else list(range(-500,501,100))
                    rows = [labels[max(x for x in labels if x<=p)] for p in pts]
                    controls = [x[3][0][0][1:6]
                                for x in earlier[panel][name][q][domain]["profiles"] if x[0]<=2*B]
                    out = evaluate(pts,rows,scores,real,B,1,controls)
                    need("nominal" in out)
                    result[domain+str(B)] = out
                    if full:
                        print(name,q,domain,B,out["status"],flush=True,file=sys.stderr)
    print(json.dumps(output,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
