"""Independent graph enumeration and minimum group calculation. Standard library."""
from functools import lru_cache
from itertools import combinations
import json
from math import comb


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def graphs(n):
    # Every graph admits a labelling by nonincreasing degree. Include ties.
    deg = [0]*n
    rows = [[] for _ in range(n)]
    for i in range(n):
        for k in range(n-i):
            rows[i].extend(combinations(range(i+1, n), k))

    def extend(i, upper, edges):
        if i == n:
            yield edges
            return
        for row in rows[i]:
            d = deg[i]+len(row)
            if d > upper:
                break
            for j in row:
                deg[j] += 1
            if all(deg[j] <= d for j in range(i+1, n)):
                yield from extend(i+1, d, edges+tuple((1 << i) | (1 << j) for j in row))
            for j in row:
                deg[j] -= 1

    yield from extend(0, n-1, ())


def coverage(edges):
    # For each exact union of labels, store the fewest edges making it.
    cost = {0: 0}
    for edge in edges:
        for mask, size in tuple(cost.items()):
            hit = mask | edge
            if cost.get(hit, 100) > size+1:
                cost[hit] = size+1
    best = [0]*(len(edges)+1)
    for mask, size in cost.items():
        best[size] = max(best[size], mask.bit_count())
    # Any selection extends one edge at a time without losing hits.
    for j in range(1, len(best)):
        best[j] = max(best[j-1], best[j])
    return tuple(best)


def collections(curves, t, d, limit):
    # Record counts relative to D. For s paired sites and D-h payments
    # the relative count is s-h and coverage requires z >= t+h.
    # Bit 0 records any count below the central block. Bit t records
    # a count at or above t. Greater counts always include t if present
    # for a contributing group with at least t edges.
    c = (t+1)//2
    options = set()
    for p in curves:
        if len(p) == 1:
            continue
        bits = 0
        for s, z in enumerate(p):
            for h in range(min(d, z-t)+1):
                bits |= 1 << (0 if s-h < c else min(s-h, t))
        options.add((len(p)-1, bits))
    states = [{0: 0}]
    for m in range(1, limit+1):
        row = {}
        for size, bits in options:
            if size <= m:
                for old, g in states[m-size].items():
                    new = old | bits
                    if row.get(new, limit+1) > g+1:
                        row[new] = g+1
        states.append(row)
    return states


def high(n, t, k):
    if not k:
        return 0
    return max(n-1+comb(2*k-1, 2), k*(n-k)+comb(k, 2),
               comb(min(n, 2*k+1), 2) if t <= 2*k+1 else 0)


def prediction(n, t, d, sites, K):
    b = max(K)
    a = b
    while a-1 in K:
        a -= 1
    ends = [i for i in K if i+1 not in K]
    if sum(ends) > sites or d+b > sites:
        return None
    clipped = d+b == sites
    k = t-a if clipped else max(0, t+d-sites-1)
    q = high(n, t, k)
    u = max(t-1, comb(t-1, 2), q)
    room = sum(ends)+(q-b if clipped else 0)
    return len(ends)+(max(0,sites-room)+u-1)//u


def compare(n, t, curves, out):
    for k in range(1, t//2+1):
        observed = max(len(p)-1 for p in curves if p[-1] >= t and
                       max(i for i, z in enumerate(p) if z == 2*i) <= k)
        require(observed == high(n,t,k), ("capacity", n,t,k))
        out['capacity'] += 1
    block = range((t+1)//2, t)
    targets = [(K, sum(1 << j for j in K))
               for r in range(1,len(block)+1) for K in combinations(block,r)]
    for d in range(65):
        if d <= n-t:
            dp = collections(curves, t, d, 100)
        for sites in range(1, 101):
            mask = (1 << (1+min(t, sites-d)))-1 if sites >= d else 0
            seen = {}
            for full, g in dp[sites].items():
                key = full & mask
                seen[key] = min(seen.get(key,101), g)
            for K, bits in targets:
                want = prediction(n,t,d,sites,K)
                require(seen.get(bits) == want, (n,t,d,sites,K,want,seen.get(bits)))
                if want is None:
                    out['infeasible'] += 1
                    continue
                case = 2 if d+max(K) == sites else int(sites < t+d)
                out["feasible"][case] += 1
                if t <= 3:
                    out["small_t"] += 1
                if t >= 4 and d <= 40 and sites <= 55:
                    out["prior_grid"][case] += 1


def matching(n, edges):
    neighbours = [0]*n
    for i, j in edges:
        neighbours[i] |= 1 << j
        neighbours[j] |= 1 << i

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask ^ bit
        choices = rest & neighbours[bit.bit_length()-1]
        value = best(rest)
        while choices:
            other = choices & -choices
            value = max(value, 1+best(rest ^ other))
            choices ^= other
        return value

    return best((1 << n)-1)


def prefixes(out):
    # Grow every extremal construction one edge at a time from t-k edges.
    for n in range(2,13):
        edges = set(combinations(range(n), 2))
        for t in range(2,n+1):
            for k in range(1,t//2+1):
                base = {(min(i,k-1),k+i) for i in range(t-k)}
                clique = set(range(k-1)) | set(range(k,2*k))
                graphs = [{(i,j) for i,j in edges if k-1 in (i,j) or {i,j} <= clique},
                          {(i,j) for i,j in edges if i < k}]
                if t <= 2*k+1:
                    graphs.append({(i,j) for i,j in edges if j <= 2*k})
                require(max(map(len,graphs)) == high(n,t,k), "extremal size")
                for graph in graphs:
                    require(base <= graph, "embedding")
                    path = sorted(base)+sorted(graph-base)
                    for length in range(len(base),len(path)+1):
                        require(matching(n,path[:length]) == k, ("prefix", n,t,k,length))
                        out['prefixes'] += 1


def jump_schedules(out):
    # Explicit installations for the one-site jump. Every arrival that
    # remains lands at a nominal centre before shifting by +/- 3/4.
    checked = 0
    for n in range(2,65):
        for g in (1,n):
            T = [(8*g+8)*((1 << i)-1) for i in range(n)]
            wall = [T[-1]+12+8*j for j in range(g)]
            if g == 1:
                sites = [(wall[0]-T[i])//2 for i in range(1,n)]
            else:
                sites = [(w-T[1])//2 for w in wall]
            require(len(set(sites)) == n-(g == 1), "distinct positions")
            for j, W in enumerate(wall):
                if g == 1:
                    pulses = [(x,0,i) for i,x in enumerate(sites,1)]
                else:
                    singles = [x for z,x in enumerate(sites) if z != j]
                    pulses = [(sites[j],0,1)]+[(x,i,None) for i,x in
                                             enumerate(singles[:n-2],2)]
                require(len(pulses) == n-1, "pulse count")
                for y in (0,1):
                    hits = set()
                    drops = 0
                    for x, a, b in pulses:
                        e = T[a]-x
                        for i,arrival in ((a,e+x-y),(b,e+W-x-y)):
                            if i is None:
                                drops += 1
                            else:
                                centre = 4*(T[i]-y)+(3 if (i+j+y)%2 else -3)
                                require(abs(4*arrival-centre) <= 4, "window")
                                hits.add(i)
                    require(drops <= n-2 and len(hits) == n, "occupation")
                checked += 1
    out["jump_assignments"] = checked


def main():
    out = dict(capacity=0, infeasible=0, feasible=[0]*3, small_t=0, prior_grid=[0]*3,
               prefixes=0, enumeration=[])
    for n in range(2,8):
        curves = set()
        count = 0
        for edges in graphs(n):
            curves.add(coverage(edges))
            count += 1
        out["enumeration"].append([n,count,len(curves)])
        for t in range(2,n+1):
            compare(n,t,curves,out)
    require(out['prior_grid'] == [52714,779,1712], "previous grid")
    prefixes(out)
    jump_schedules(out)
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
