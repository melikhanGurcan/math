"""Exact endpoint and annotation checks on derived timing features."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def need(x):
    if not x:
        raise ArithmeticError("Feature or consistency check failed")


def ceil4(n):
    return (n + 3) // 4


def summaries(a, b, p, q):
    width = max(max(p), max(q)) - min(min(p), min(q))
    return (a + 48, b + 48, ceil4(width), sum(abs(x-y) <= 8 for x,y in zip(p,q)))


def consensus(p, q, radius=2):
    # Both features of a site have to pass together. Empty bands never count.
    bands = [(max(x,y)-2*radius, min(x,y)+2*radius) for x,y in zip(p,q)]
    return max(sum(u <= a <= v for u,v in bands) for a,_ in bands)


def window(sites, a, b):
    p, q = [], []
    for lag, left, right in sites:
        p.append(lag)
        q.append(lag + max(range(a,b+1),key=right.__getitem__)
                 - max(range(a,b+1),key=left.__getitem__))
    return p, q


def trimmed(extremes, b):
    # For b retained groups and a hypothesized leftmost lag x, the
    # b-th smallest upper endpoint among those starting at or after x
    # is optimal. Verify independently by scanning displacement bands.
    answer = []
    for x,_ in extremes:
        ends = sorted(hi for lo,hi in extremes if lo >= x)
        if len(ends) >= b:
            answer.append(ceil4(ends[b-1]-x))
    r = min(answer)
    def possible(u):
        spans = [(hi-2*u,lo+2*u) for lo,hi in extremes]
        return any(sum(a<=d<=c for a,c in spans)>=b for d,_ in spans)
    need(possible(r) and (not r or not possible(r-1)))
    return r


def room(rows):
    n = len(rows)
    sites = [(lag,bytes.fromhex(x),bytes.fromhex(y)) for lag,x,y in rows]
    need(n in (22,37) and all(type(p) is int and
         all(sorted(z)==list(range(194)) for z in (x,y)) for p,x,y in sites))
    primary = [p for p,_,_ in sites]
    trace = []
    sets = {k:[[p,p] for p in primary] for k in ("fixed","nearby","wide")}
    # Increment right endpoints. Ranks are unique and encode the leftmost tie rule.
    for a in range(194):
        u, v = [a]*n, [a]*n
        for b in range(a,194):
            later = []
            for i,(lag,left,right) in enumerate(sites):
                if left[b] > left[u[i]]:
                    u[i] = b
                if right[b] > right[v[i]]:
                    v[i] = b
                later.append(lag+v[i]-u[i])
            for key,ok in [("fixed",a==0 and b==192),("nearby",a==0 and b>=191),
                           ("wide",b-a>=47)]:
                if ok:
                    for edge,t in zip(sets[key],later):
                        if t<edge[0]:
                            edge[0] = t
                        if t>edge[1]:
                            edge[1] = t
            trace.append(summaries(a,b,primary,later))
    need(len(trace)==18915)
    # Direct rescans at both extremes and the reference window.
    for rec in [min(trace,key=lambda t:t[j]) for j in (2,3)] + [
            max(trace,key=lambda t:t[j]) for j in (2,3)] + [trace[192]]:
        a,b = rec[0]-48,rec[1]-48
        need(summaries(a,b,*window(sites,a,b))==rec)
    def stats(values):
        return {"windows":len(values), "radius":[min(t[2] for t in values),max(t[2] for t in values)],
                "individually_at_two":[min(t[3] for t in values),max(t[3] for t in values)],
                "distinct_outcomes":len({t[2:] for t in values})}
    base = window(sites,0,192)
    need(trace[192][:2]==(48,240))
    triangle = {x[:2]:x[2] for x in trace}
    jumps = [(abs(z-triangle[e]),(a,b),e) for (a,b),z in triangle.items()
             for e in [(a,b+1),(a+1,b)] if e in triangle]
    need(len(jumps)==194*193)
    # A 48-sample minimum width is a distinct diagnostic.
    quota = (9*n+9)//10
    profiles = {k:[trimmed(value,quota),trimmed(value,n)] for k,value in sets.items()}
    need(profiles["fixed"][1]==trace[192][2])
    need(all(x<=y<=z for x,y,z in zip(*profiles.values())))
    return {"minimum_retained":quota,"min_radii":profiles,"sites":n,"primary_radius":ceil4(max(primary)-min(primary)),
            "reference":[*trace[192][2:],consensus(*base)],
            "all":stats(trace),"width_at_least_48":stats([t for t in trace if t[1]-t[0]>=47]),
            "radii_histogram":dict(sorted(Counter(t[2] for t in trace).items())),
            "first_minimum":min(trace,key=lambda t:t[2])[:2],
            "first_maximum":max(trace,key=lambda t:t[2])[:2],
            "largest_step":max(jumps,key=lambda x:x[0]),
            "changed_steps":sum(bool(x[0]) for x in jumps)}


def annotation(rows):
    need(len(rows)==96)
    result = []
    for b in range(1,8):
        required,free = [],[]
        for a in rows:
            need(len(a)==7 and all(type(t) is int for t in a))
            for mandatory,out in [(True,required),(False,free)]:
                # Scan exact spans independently of the subset oracle.
                width = min(y-x for x in a for y in a
                            if (not mandatory or x <= a[0] <= y)
                            and sum(x <= z <= y for z in a)>=b)
                alt = min(max(a[j] for j in S)-min(a[j] for j in S)
                          for S in combinations(range(7),b) if not mandatory or 0 in S)
                need(alt==width)
                out.append(ceil4(width))
        result.append({"kept":b,"pass_at_two_required":sum(x<=2 for x in required),
                       "pass_at_two_free":sum(x<=2 for x in free),
                       "max_radius_required":max(required),"strict_cost_of_direct":sum(
                           x>y for x,y in zip(required,free))})
    return result


def main():
    d = json.loads(Path(__file__).with_name("features.json").read_text())
    labelled = annotation(d.pop("labels"))
    need(len(d)==8)
    return {"blocks":{name:room(rows) for name,rows in d.items()},"annotation":labelled}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
