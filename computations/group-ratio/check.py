"""Check successive exact optima from graph enumeration, and explicit schedules."""
import hashlib
from itertools import combinations
import json
from pathlib import Path
import runpy


def require(value, tag):
    if not value:
        raise ValueError(tag)


def projected(row, cap, t):
    mask = (1 << (1+min(t,cap)))-1 if cap >= 0 else 0
    result = {}
    for bits, groups in row.items():
        key = bits & mask
        result[key] = min(result.get(key,1+groups), groups)
    return result


def compare(source):
    out = []
    for n in range(2,8):
        profiles = {source["coverage"](edges) for edges in source["graphs"](n)}
        factor = 4 if n == 3 else n
        cases = big_cases = sharp = 0
        best = [0,1]
        for t in range(2,n+1):
            block = range((t+1)//2,t)
            targets = [sum(1 << j for j in xs)
                       for r in range(1,len(block)+1) for xs in combinations(block,r)]
            for d in range(65):
                if d <= n-t:
                    dp = source["collections"](profiles,t,d,100)
                before = projected(dp[1],1-d,t)
                for m in range(1,100):
                    after = projected(dp[m+1],m+1-d,t)
                    for key in targets:
                        if key not in before:
                            continue
                        require(key in after, "lost feasibility")
                        a, b = before[key], after[key]
                        require(b <= factor*a, ("ratio",n,t,d,m,key))
                        cases += 1
                        if t >= 3:
                            require(b <= (n-1)*a, "strict bound")
                            big_cases += 1
                        equal = b == factor*a
                        require(equal == (t == 2 and m == d+1 == factor-1),
                                ("equality",n,t,d,m,key,a,b))
                        sharp += int(equal)
                        if best[1]*b > best[0]*a:
                            best = [b,a]
                    before = after
        require(best == [factor,1], "factor absent")
        out.append(dict(n=n, comparisons=cases, t_at_least_three=big_cases,
                        equalities=sharp, max_ratio=best))
    return out


def schedule(n, expanded):
    L = 4 if n == 3 else n
    groups = L if expanded else 1
    T = [(8*groups+8)*((1 << i)-1) for i in range(n)]
    wall = [T[-1]+12+8*i for i in range(groups)]
    if n == 3:
        T.append(T[-1]+wall[-1]+12)
    if expanded:
        edges = [(i,0,1) for i in range(L)]
        used = [(0,0,1)]+[(i,i+1,None) for i in range(1,L-1)]
    elif n == 3:
        edges = [(0,0,1),(0,1,2),(0,0,2)]
        used = [(0,0,1),(1,1,2),(2,3,None)]
    else:
        edges = [(0,0,i) for i in range(1,n)]
        used = [(i-1,0,i) for i in range(1,n)]
    sites = [(wall[j]-T[b]+T[a])//2 for j,a,b in edges]
    require(len(set(sites)) == L-1+int(expanded), "sites")
    require(len(set(i for i,_,_ in used)) == len(used) == L-1, "pulses")
    for y in (0,1):
        hits = set()
        dropped = 0
        for i,a,b in used:
            x = sites[i]
            e = T[a]-x
            for label, arrival in ((a,e+x-y),(b,e+wall[0]-x-y)):
                if label is None:
                    dropped += 1
                else:
                    require(arrival == T[label]-y, "nominal hit")
                    hits.add(label)
        require(dropped <= L-2 and len(hits) == L, "budget")
    return dict(times=T, sites=sites, W=wall[0], assignments=used)


def main():
    path = Path(__file__).resolve().parents[1]/"group-counts"/"check.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() ==
            "50ddaee5d0996e0f7372c54005cf02a7f33785a1d8af03595037800c01b2938e",
            "unexpected graph calculation")
    trials = compare(runpy.run_path(str(path)))
    for n in range(2,65):
        schedule(n,False)
        schedule(n,True)
    print(json.dumps(dict(grid=trials,total=sum(i["comparisons"] for i in trials),
                          narrow=sum(i["t_at_least_three"] for i in trials),
                          schedules=126,triangle=[schedule(3,x) for x in (False,True)]),
                     sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
