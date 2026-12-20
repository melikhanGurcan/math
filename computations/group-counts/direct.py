"""Finite checks of the direct upper bound in Sections 7 and 8."""
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import json
import runpy


def require(condition, note):
    if not condition:
        raise ValueError(note)


def neighbours(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        require(a < b and b not in adj[a], "simple graph")
        adj[a].add(b)
        adj[b].add(a)
    return adj


def best(adj):
    # Lexicographic minimum of (-size, covered degree sum, sorted edges).
    # At the first vertex, branch on omission or each available partner.
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0, 0, ()
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        value = solve(rest)
        for j in adj[i]:
            if rest & (1 << j):
                k, cost, edges = solve(rest ^ (1 << j))
                value = min(value, (k-1, cost+len(adj[i])+len(adj[j]),
                                    ((i,j),)+edges))
        return value

    return solve((1 << len(adj))-1)[2]


def check(n, edges, counts):
    adj = neighbours(n, edges)
    match = best(adj)
    j = len(match)
    m = len(edges)
    partner = {a:b for i,l in match for a,b in ((i,l),(l,i))}
    W = set(partner)
    V = {i for i in range(n) if adj[i]}
    X = V-W
    require(len(W) == 2*j and all(not (adj[u] & X) for u in X), "packing")
    for u in X:
        for x in adj[u]:
            require(len(adj[partner[x]]) <= len(adj[u]), "one switch")
            counts["switches"] += 1
    if len(X) < 2:
        require(m <= comb(min(n,2*j+1),2), "dense bound")
        counts["dense"] += 1
        return

    A = {x for x in W if adj[x] & X}
    H = {x for x in A if len(adj[x] & X) >= 2}
    s = len(H)
    r = len(A)-s
    first = n-1+comb(2*j-1,2)
    second = j*(n-j)+comb(j,2)
    if not H:
        counts["thin"] += 1
        for u, v in combinations(X,2):
            require(not adj[u] & adj[v], "two exposed neighbourhoods")
            for x in adj[u]:
                for y in adj[v]:
                    P = {partner[x],partner[y]}
                    cost = sum(len(adj[p]) for p in P)
                    outgoing = sum(len(adj[z] & X) for z in W-P)
                    require(len(P) == 2 and cost <= 2*j and outgoing <= 2*j-2,
                            "two partners")
                    require(m <= comb(2*j-2,2)+cost+outgoing <= first,
                            "two partner bound")
                    counts["two_partner_charges"] += 1
    else:
        counts["one_strong" if s == 1 else "several_strong"] += 1
        P = {partner[x] for x in H}
        avoided = {partner[x] for x in A}
        require(not (A & P) and len(P) == s and r <= 2*(j-s), "disjoint partners")
        for x in H:
            require(not adj[partner[x]] & (X | avoided), "short augmentation")
            for u, v in combinations(adj[x] & X,2):
                require(adj[u] | adj[v] <= A and adj[u] & adj[v] <= H,
                        "degree sum")
                counts["exposed_pairs"] += 1
        d = max(len(adj[p]) for p in P)
        require(2*d <= 2*s+r and d+s+r <= 2*j, "degree constraints")
        internal = comb(2*j-s,2)
        incident = sum(len(adj[p]) for p in P)
        outgoing = sum(len(adj[x] & X) for x in W-P)
        charge = internal+s*d+s*(n-2*j)+r
        require(m <= internal+incident+outgoing <= charge <= max(first,second),
                "edge charge")
        if s >= 2:
            sixF = 6*internal+2*s*(2*j+s)+6*s*(n-2*j)+12*(j-s)
            common = (j-s)*(5*s-9)
            require(6*first-sixF == common+3*(s-1)*(5*j-2*n), "first slope")
            require(6*second-sixF == common+3*(j-s)*(2*n-5*j), "second slope")
            require(6*charge <= sixF <= 6*max(first,second), "envelope")
            counts["lower_slope" if 2*n <= 5*j else "upper_slope"] += 1
        counts["charge_equality"] += int(m == charge)
    require(m <= max(first,second), "sparse bound")
    counts["sharp_sparse"] += int(m == max(first,second))


def panels():
    # Joins attaining the two extremal bounds, plus disjoint triangles
    # to exercise both strong contacts and contacts with one neighbour.
    for n in range(4,15):
        all_edges = list(combinations(range(n),2))
        for k in range(1,(n-2)//2+1):
            yield n, [(a,b) for a,b in all_edges if a == 0 or b < 2*k]
            yield n, [(a,b) for a,b in all_edges if a < k]
    for k in range(1,6):
        n = 2*k+5
        yield n, [(a,b) for a,b in combinations(range(n),2)
                  if (a < k and b < n-3) or a >= n-3]


def control():
    # Disjoint paths on five and three vertices. A maximum matching
    # chosen without the secondary criterion can fail the degree test.
    adj = neighbours(8, [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7)])
    wrong = [(0,1),(2,3),(5,6)]
    chosen = best(adj)
    cost = lambda match: sum(len(adj[x])+len(adj[y]) for x,y in match)
    require(len(chosen) == len(wrong) and cost(chosen) < cost(wrong), "tie break")
    require(len(adj[2]) > len(adj[4]), "negative control")
    return {"maximum_size":len(chosen), "arbitrary_cost":cost(wrong),
            "minimum_cost":cost(chosen)}


def main():
    path = Path(__file__).with_name("check.py")
    require(hashlib.sha256(path.read_bytes()).hexdigest() ==
            "50ddaee5d0996e0f7372c54005cf02a7f33785a1d8af03595037800c01b2938e",
            "unexpected graph generator")
    graphs = runpy.run_path(str(path))["graphs"]
    counts = dict.fromkeys(["dense","thin","one_strong","several_strong",
                            "switches","two_partner_charges","exposed_pairs",
                            "lower_slope","upper_slope","charge_equality","sharp_sparse"],0)
    sizes = {}
    for n in range(2,8):
        sizes[n] = 0
        for masks in graphs(n):
            edges = [((mask & -mask).bit_length()-1, mask.bit_length()-1)
                     for mask in masks]
            check(n,edges,counts)
            sizes[n] += 1
    extra = 0
    for n,edges in panels():
        check(n,edges,counts)
        extra += 1
    require(all(counts.values()), "branch coverage")
    print(json.dumps(dict(sorted_degree_graphs=sizes, additional=extra, checks=counts,
                          degree_control=control()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
