"""Exact checks for fixed site counts and prescribed runs of feasible counts."""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import runpy


def require(ok, label):
    if not ok:
        raise ValueError(label)


def graphs(n):
    edges = [(1 << a) | (1 << b) for a, b in combinations(range(n), 2)]
    for size in range(len(edges)+1):
        yield from combinations(edges, size)


def profile(g):
    # Compute the largest number of occupied vertices for each
    # cardinality, without computing a maximum matching.
    choices = [(0, 0)]
    for edge in g:
        choices += [(k+1, hits | edge) for k, hits in choices]
    caps = [-1]*(len(g)+1)
    for k, hit in choices:
        caps[k] = max(caps[k], hit.bit_count())
    return tuple(caps)


def possible(caps, b, d):
    return {k+h for k, v in enumerate(caps) for h in range(d+1) if v+h >= b}


def runs(values):
    return sorted(x for x in values if x+1 not in values)


def interval_optimum(curves, b, d):
    # Intervals before imposing the total-site cutoff. Keep the
    # latest left endpoint at each right endpoint.
    intervals = {}
    for caps in curves:
        values = possible(caps, b, d)
        if not values:
            continue
        left, right = min(values), max(values)
        require(values == set(range(left, right+1)), "group is not an interval")
        intervals[right] = max(left, intervals.get(right, -1))
    by_end = {}
    for right, left in sorted(intervals.items()):
        by_end[right] = 1+max([0]+[v for k, v in by_end.items() if k+1 < left])
    return max(by_end.values(), default=0)


def maximum(n, b, d):
    if b > n+d:
        return 0
    return max(1, ((b-d)//2+1)//2)


def crossed(t, k, m):
    # A graph with m edges, t incident vertices, matching number t-k.
    l = t-k
    edges = [(1 << min(i, l-1)) | (1 << (l+i)) for i in range(k)]
    edges += [(1 << (l-1)) | (1 << (l+i)) for i in range(m-k)]
    require(len(set(edges)) == m and all(x.bit_count() == 2 for x in edges), "edges")
    return tuple(edges)


def realise(n, b, d, cache):
    if b > n+d:
        return set()
    t = b-d
    if t < 2:
        groups = [crossed(n, n-1, n-1)]
    else:
        groups = [crossed(t, k, k) for k in range((t+1)//2, t, 2)]
    total = sum(map(len, groups))
    while total < max(map(len, groups))+d:
        groups.append(groups[0])
        total += len(groups[0])
    values = set()
    for g in set(groups):
        if g not in cache:
            cache[g] = profile(g)
        values.update(x for x in possible(cache[g], b, d) if x <= total)
    return values


def collections(curves, b, d, limit):
    # All nonempty groups, including groups contributing no counts.
    # An empty graph can be ignored here because t >= 3.
    options = [(len(p)-1, frozenset(possible(p, b, d))) for p in curves if len(p)>1]
    states = [{frozenset(): 0}]
    for sites in range(1, limit+1):
        current = {}
        for size, values in options:
            if size <= sites:
                for old, cost in states[sites-size].items():
                    fresh = old | values
                    current[fresh] = min(current.get(fresh, cost+1), cost+1)
        states.append(current)
        clipped = {}
        for x, cost in current.items():
            values = frozenset(i for i in x if i <= sites)
            clipped[values] = min(clipped.get(values, cost), cost)
        yield sites, clipped


def verify_inverse(n, curves, out):
    for t in range(3, n+1):
        for d in range(n+1):
            # n ordinary labels, no late labels, F chosen so B = t+D.
            # If B>n append B-n late labels.
            b = t+d
            block = range((t+1)//2+d, b)
            for sites, choices in collections(curves, b, d, 17):
                observed = max(len(runs(k)) for k in choices)
                for r in range(2, 5):
                    c = (t+1)//2
                    want = 4*r-2 <= t and max(r*(c+r-1), d+c+2*r-2) <= sites
                    require((observed >= r) == want, ("joint bound", n,t,d,sites,r))
                    out["joint_checks"] += 1
                for length in range(1, len(block)+1):
                    for target in combinations(block, length):
                        K = frozenset(target)
                        ends = runs(K)
                        cost = sum(x-d for x in ends)
                        possible_at_size = max(cost, max(ends)) <= sites
                        require((K in choices) == possible_at_size, ("inverse", n,t,d,sites,K))
                        out["inverse_checks"] += 1
                        if t >= 4 and sites >= b and possible_at_size:
                            limit = (t-1)*(t-2)//2
                            groups = len(ends)+(sites-cost+limit-1)//limit
                            require(choices[K] == groups, ("groups", n,t,d,sites,K))
                            out["minimum_group_checks"] += 1


def main():
    path = Path(__file__).resolve().parents[1] / "imperfect-peaks" / "check.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() ==
            "774aad125d01f7c22c28fd5d8288a48a645b97933bcdf488f8f7be46f1d9a2b9",
            "unexpected sibling calculation")
    acoustic = runpy.run_path(str(path))
    out = dict(joint_checks=0, inverse_checks=0, minimum_group_checks=0)
    cache = {}
    upper = lower = 0
    stats = []
    for n in range(2,17):
        curves = set()
        count = tested = 0
        if n <= 5:
            for g in graphs(n):
                count += 1
                curves.add(profile(g))
        for p in range(4):
            for f in range(n+p+2):
                for d in range(n+p+2):
                    b = max(0, n+p-f)
                    target = maximum(n,b,d)
                    seen = realise(n,b,d,cache)
                    lower += 1
                    if curves:
                        require(interval_optimum(curves,b,d) == target, ("upper",n,p,f,d))
                        upper += 1
                        tested += 1
                    require(len(runs(seen)) == target, ("construction",n,p,f,d))
        if curves:
            stats.append([n,count,len(curves),tested])
            verify_inverse(n,curves,out)
    out['graphs_n_number_profiles_cases'] = stats
    out['unrestricted_optima'] = upper
    out['unrestricted_constructions'] = lower
    out['concrete_graphs_in_cache'] = len(cache)
    # Additional unlabelled profiles via exact subset recursion.
    for n in (6,7):
        curves = all_curves(n)
        out["profiles_n"+str(n)] = len(curves)
        verify_inverse(n,curves,out)
    inverse_constructions(out)
    # The condition M >= B cannot simply be deleted in the group formula.
    a, z = profile(crossed(6,3,3)), profile(crossed(12,11,11))
    sets = [sorted(x for x in possible(p,16,10) if x<=14) for p in (a,z)]
    require(sets == [[13],[]], "cutoff example")
    out["small_cap_groups"] = sets
    result = acoustic["count"](acoustic["six"](extra=(1400,1900)))
    require(result["counts"] == [[] for _ in range(15)] + [[4,6]], "eight windows")
    out['eight_windows'] = {k:result[k] for k in ('counts','checks','signatures','classes','leaves')}
    out['eight_windows']['proofs'] = result["witnesses"][15]
    print(json.dumps(out, indent=2, sort_keys=True))


def inverse_constructions(out):
    tested = 0
    for t in range(3,17):
        for k in range((t+1)//2,t):
            for m in range(k,t):
                cap = profile(crossed(t,k,m))
                for d in (0,1,5,20):
                    require(possible(cap,t+d,d) == set(range(d+k,d+m+1)), "crossed")
                    tested += 1
    out['crossed_graph_checks'] = tested


def all_curves(n):
    # Each byte j stores a mask of occupied-label counts for j edges.
    # Union over single deletions collects all proper subgraphs.
    edges = [(1 << i) | (1 << j) for i,j in combinations(range(n),2)]
    incident = bytearray(1 << len(edges))
    table = [1] * len(incident)
    for i in range(1, len(table)):
        low = i & -i
        incident[i] = incident[i ^ low] | edges[low.bit_length()-1]
        score = 1 << (8*i.bit_count()+incident[i].bit_count())
        rest = i
        while rest:
            bit = rest & -rest
            score |= table[i ^ bit]
            rest ^= bit
        table[i] = score
    curves = set()
    for mask in set(table):
        curve = []
        while mask:
            curve.append((mask & 255).bit_length()-1)
            mask >>= 8
        curves.add(tuple(curve))
    return curves


if __name__ == "__main__":
    main()
