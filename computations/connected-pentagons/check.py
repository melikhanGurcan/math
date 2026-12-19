"""Reproduce exact support and deletion checks on chains of pentagons.

Requires Python 3.11 or later. No floating-point tolerance is used.
The integer elimination branch receives only the coefficient matrix,
the right sides and the set of deleted rows. Its answers are compared
with the classification in the note, not used to derive that list.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, ceil
from collections import Counter
import json

def check(ok, reason):
    if not ok:
        raise ValueError(reason)

# Labels 2j and 2j+1 denote A_j and B_j. Label 2m+2+j denotes E_j.
# Each pentagon uses the rows P_j, P_{j+1}, E_j in this order.
N=((1,0),(1,2),(-1,1),(-1,-1),(1,-2))
PAIR_POINTS=((3,2),(-1,2),(-1,0),(-1,-2),(3,-2))
TRIPLE_POINTS=((-1,-4),(2,-4),(5,-4))
PAIRS={'A':(1,0),'B':(0,1),'C':(1,1)}
# With a unit incoming state (a,b), choose e, then c,d are fixed.
EXTRA={('A','A'):Q(1),('A','C'):Q(0),('B','A'):Q(3),
         ('B','B'):Q(1,3),('B','C'):Q(1),('C','A'):Q(4),
         ('C','B'):Q(0),('C','C'):Q(1)}

def labels(m,j):
    return (2*j,2*j+1,2*j+2,2*j+3,2*m+2+j)

def model(m):
    check(type(m) is int and m>0,'block count')
    rows=[{} for _ in range(3*m+2)]
    for j in range(m):
        for v,(x,y) in zip(labels(m,j),N,strict=True):
            rows[v][2*j]=x
            if y:
                rows[v][2*j+1]=y
    return rows

def edge(m,j,k):
    v=labels(m,j)
    return frozenset((v[k],v[(k+1)%5]))

def triples(m):
    return [frozenset(2*m+2+i for i in range(j,j+3)) for j in range(m-2)]

def facets(m):
    return {edge(m,j,k) for j in range(m) for k in range(5)}|set(triples(m))

def boundary(m):
    return [edge(m,0,0),edge(m,m-1,2)]+[edge(m,j,k) for j in range(m) for k in (1,3,4)]

def point(m,j,points):
    # Extend to both ends, taking increasing weights towards the selected patch.
    s=len(points)
    X=[None]*m
    for i in range(j):
        X[i]=tuple(8**i*t for t in PAIR_POINTS[2])
    for i,p in enumerate(points):
        X[j+i]=tuple(8**m*t for t in p)
    for i in range(j+s,m):
        X[i]=tuple(8**(m-1-i)*t for t in PAIR_POINTS[0])
    return tuple(y for x in X for y in x)

def check_improvement(rows,D,X):
    check(len(X)==2*((len(rows)-2)//3) and all(type(t) in (int,Q) for t in X),'primal shape')
    check(all(sum(c*X[i] for i,c in r.items())<=-1 for k,r in enumerate(rows) if k not in D),'primal row')

def check_dual(rows,U,D=frozenset()):
    check(len(U)==len(rows) and all(type(t) in (int,Q) and t>=0 for t in U) and sum(U)==1,'dual shape')
    check(all(U[t]==0 for t in D),'masked row')
    c=[Q(0)]*(2*((len(rows)-2)//3))
    for row,w in zip(rows,U,strict=True):
        for i,v in row.items():
            c[i]+=v*w
    check(not any(c),'dual column')

def lift(m,states):
    check(len(states)==m+1,'state count')
    u=list(map(Q,PAIRS[states[0]]))
    E=[]
    for s,t in zip(states,states[1:]):
        a,b=u[-2:]
        e=EXTRA[s,t]*max(a,b)
        c=(a-b+3*e)/2
        d=(a+3*b-e)/2
        check((c,d)==tuple(max(c,d)*v for v in PAIRS[t]) and max(c,d)>0,'lift')
        u.extend([c,d])
        E.append(e)
    u.extend(E)
    total=sum(u)
    return [x/total for x in u]

def avoiding(m,D):
    states=[None]*(m+1)
    j=0
    while j<m:
        if 2*m+2+j not in D:
            j+=1
            continue
        if j+1<m and 2*m+3+j in D:
            states[j:j+3]='ACB'
            j+=2
        else:
            states[j:j+2]='AC' if 2*j+2 not in D else 'CB'
            j+=1
    for j,s in enumerate(states):
        if s is None:
            states[j]='B' if 2*j in D else 'A' if 2*j+1 in D else 'C'
    return lift(m,states)

# Exact feasibility by eliminating successive real variables. Rows store (M_i,b_i).
# This branch never uses the proposed local obstruction list or transition states.
@lru_cache(maxsize=200000)
def eliminate(rows):
    if not rows:return True
    if len(rows[0])==1:return min(r[0] for r in rows)>=0
    nxt={r[1:] for r in rows if r[0]==0}
    for p,n in product((r for r in rows if r[0]>0),(r for r in rows if r[0]<0)):
        w=tuple(p[0]*y-n[0]*x for x,y in zip(p[1:],n[1:],strict=True))
        d=gcd(*w) or 1
        nxt.add(tuple(x//d for x in w))
    return eliminate(tuple(sorted(nxt)))


def merge(d,key,cost,count):
    if key not in d or cost < d[key][0]:
        d[key] = (cost,count)
    elif cost == d[key][0]:
        d[key] = (cost,d[key][1]+count)


def optimum(d):
    low = min(t for t,count in d.values())
    return low, sum(count for t,count in d.values() if t == low)


def count_words(m):
    # First recurrence uses only the nonnegative lifts in the table.
    scores = {s:(sum(v),1) for s,v in PAIRS.items()}
    for j in range(m):
        nxt = {}
        for (s,t),e in EXTRA.items():
            cost,number = scores[s]
            merge(nxt,t,cost + sum(PAIRS[t]) + int(e>0),number)
        scores=nxt
    return optimum(scores)


def count_covers(m):
    # Second recurrence uses the deletion hypergraph directly. The state
    # records the last pair and the number of consecutive omitted E rows.
    scores = {(s,0):(sum(v),1) for s,v in PAIRS.items()}
    for j in range(m):
        nxt = {}
        for (s,z),(cost,number) in scores.items():
            for t,e in product(PAIRS,(0,1)):
                if not (PAIRS[s][1] or PAIRS[t][0]):
                    continue
                if not e and (z == 2 or not PAIRS[s][0] or not PAIRS[t][1]):
                    continue
                key=(t,0 if e else z+1)
                merge(nxt,key,cost + sum(PAIRS[t]) + e,number)
        scores=nxt
    return optimum(scores)


def predicted(m):
    q,r=divmod(m,3)
    return (5*m+4)//3,(2*q+2,(q+1)*(2*q+5),1)[r]


def verify_counts(limit):
    for m in range(1,limit+1):
        check(count_words(m)==count_covers(m)==predicted(m),'multiplicity')
    return limit


def exhaustive(m):
    rows=model(m)
    n=len(rows)
    dense=[tuple(r.get(j,0) for j in range(2*m))+(-1,) for r in rows]
    checks=facets(m)
    predicted_masks={sum(1<<i for i in D) for D in checks}
    wins=set()
    minimal=set()
    nonwins=Counter()
    for mask in range(1<<n):
        can=eliminate(tuple(r for i,r in enumerate(dense) if not mask>>i&1))
        if can:
            wins.add(mask)
            if not any(mask^(1<<i) in wins for i in range(n) if mask>>i&1):
                minimal.add(mask)
        else:
            D={i for i in range(n) if mask>>i&1}
            U=avoiding(m,D)
            check_dual(rows,U,D)
            nonwins[n-len(D)]+=1
        check(can==any(mask&h==h for h in predicted_masks),'wrong classification')
    check(minimal==predicted_masks,'minimal sets')
    check((min(nonwins),nonwins[min(nonwins)])==predicted(m),'shortest count')
    return dict(m=m, masks=1<<n, improving=len(wins), retained_certificates=(1<<n)-len(wins),
                minimal_edges=Counter(x.bit_count() for x in minimal), min_support=min(nonwins),
                shortest_count=nonwins[min(nonwins)])

def packing_bound(m):
    # Row-disjoint pentagon cuts and extra edges.
    clusters=[]
    for j in range(0,m,3):
        clusters.append((set(labels(m,j)),3))
        if j+2<m:
            # e_(j+1) -- b_(j+2), e_(j+2) -- a_(j+2).
            clusters.extend([(edge(m,j+1,3),1),(edge(m,j+2,4),1)])
    if m%3!=1:
        clusters.append((edge(m,m-1,2),1))
    used=set()
    for g,w in clusters:
        check(used.isdisjoint(g),'partition')
        used.update(g)
    return sum(w for g,w in clusters)

def general(m):
    R=model(m);n=len(R)
    edges=facets(m)
    for j in range(m):
        for k in range(5):
            check_improvement(R,edge(m,j,k),point(m,j,[PAIR_POINTS[k]]))
    for j,D in enumerate(triples(m)):
        check_improvement(R,D,point(m,j,TRIPLE_POINTS))
    for i in range(n):
        check_dual(R,avoiding(m,{i}),{i})
    degrees=Counter(i for pair in boundary(m) for i in pair)
    check(len(set(boundary(m)))==n and set(boundary(m))<=edges,'perimeter edges')
    # Walk the perimeter. At degree two, connectedness is the remaining
    # condition to make this a single cycle through all row labels.
    seen, pending = set(), [0]
    while pending:
        vertex = pending.pop()
        if vertex in seen:
            continue
        seen.add(vertex)
        for pair in boundary(m):
            if vertex in pair:
                pending.extend(pair-seen)
    check(seen==set(range(n)),'disconnected perimeter')
    check(len(degrees)==n and set(degrees.values())=={2},'fractional witness')
    check(len(edges)==4*m+1+max(0,m-2),'facet count')
    q,r=divmod(m,3)
    word='A'+'CBA'*q+('','A','CB')[r]
    T=lift(m,word)
    check_dual(R,T)
    s=sum(t>0 for t in T)
    # The local potential counts only signs, not the relative magnitudes.
    def phi(a,b):
        return 1+int(a>0)+2*int(b>0)
    for j in range(m):
        a,b,c,d,e=(T[i] for i in labels(m,j))
        spent=sum(v>0 for v in (a,b,e))
        check(5+phi(a,b)<=3*spent+phi(c,d),'local potential')
    check(phi(c,d)<=3*((c>0)+(d>0)), 'terminal potential')
    check(s==packing_bound(m)==(5*m+4)//3,'rounding')
    return {'m':m,'rows':n,'minimum':s,'fractional':str(Q(n,2)),'global_ceiling':ceil(Q(n,2)),
            'gap':s-ceil(Q(n,2)), 'shortest_count':predicted(m)[1],'minimal_deletions':len(edges)}

def controls():
    rows=model(3)
    D=triples(3)[0]
    # A non-edge minimal triple refutes an edge-only criterion.
    check(not any(d<=D for d in boundary(3)),'triple')
    for i in D:check_dual(rows,avoiding(3,D-{i}),D-{i})
    x=point(3,0,TRIPLE_POINTS)
    t=lift(3,'ACBA')
    def reject(f):
        try:f()
        except ValueError:return
        raise RuntimeError('negative test accepted')
    reject(lambda:model(0))
    reject(lambda:check_improvement(rows,D-{min(D)},x))
    reject(lambda:check_improvement(rows,D,(0,)*6))
    reject(lambda:check_dual(rows,[Q(1,len(rows))]*len(rows)))
    reject(lambda:check_dual(rows,[u*2 for u in t]))
    reject(lambda:check_dual(rows,t,D))
    reject(lambda:check_dual(rows,[Q(0)]*len(rows)))
    reject(lambda:check_dual(rows,[*t[:-1],-t[-1]]))
    return 8

if __name__=='__main__':
    small=[exhaustive(m) for m in range(1,5)]
    family=[general(m) for m in [1,2,3,4,5,6,10,29,30,60]]
    print(json.dumps(dict(exhaustive=small, total_masks=sum(t['masks'] for t in small),
                          explicit_witnesses=family, negative_tests=controls(),
                          counts_checked_through=verify_counts(180),
                          arithmetic='exact integers and rational numbers'),indent=2,sort_keys=True))
