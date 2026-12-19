"""Exact, offline checks for networks replacing original measurement rows."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter

def check(p):
    if not p:
        raise ArithmeticError("inconsistent certificate")

def subsets(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        yield from combinations(xs,k)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def data(pieces_name,m):
    # The table in Section 3 gives a separate example for m=0.
    interior = {
        'A': (F(1,2),1,0),
        'B': (F(1,2),2,0),
        'BC': (F(1,2),7,1),
        'AB': (F(1,2),F(3,2),0),
        'ABC': (F(1,2),6,1),
    }
    boundary = {
        'A': (F(7,6),F(17,6),0),
        'B': (F(1,2),F(509,54),0),
        'BC': (F(1,2),F(509,54),1),
        'AB': (F(97,87),F(97,29),0),
        'ABC': (F(388,591),F(1552,197),F(776,591)),
    }
    r,d,h = (boundary if m else interior)[pieces_name]
    k = len(pieces_name)
    d,h = F(d),F(h)
    a,b,l = F(m<2), F(m<3), F(m<4)
    x = (F(118,27)-89*r/9,F(170,27)-109*r/9,F(155,27)-97*r/9,
         F(-5),2*r-F(4,3),44*r/9-F(109,27))
    c = 10+x[0]-d
    check(F(7,60)<=r<=F(7,6) and d>0 and c>=0)
    pieces = (d/3,(3*d-3*h-2*r)/7,(3*d-8*r)/7)
    E = max(pieces)
    z = min(h,2*r,max(0,2*(d-3*r)/9))
    v = d-3*E-z
    y = tuple(xi+s for xi,s in zip(x,(-d,-3*v-z,d,0,v,z)))
    unit = [tuple(int(i==j) for j in range(6)) for i in range(6)]
    specs = [(unit[i],a0,0,0) for i,a0 in enumerate((10,18,20,5,7,9))]
    specs += [((1,0,0,-1,-3,2),0,4,5), ((0,1,0,-1,3,2),0,0,3),
              ((0,0,1,-1,-1,2),0,4,3), ((1,0,0,-1,-2,1),0,8-10*r,1),
              ((0,1,0,-1,3,1),0,3,1), ((0,0,1,-1,2,2),0,0,3),
              ((1,0,0,-1,1,1),0,4,3)]
    rows = {}
    for N,H,D,W in specs:
        for s in (-1,1):
            rows['u'+str(len(rows))] = tuple(s*j for j in N),H+s*D,W
    for j,lo,hi in [(0,-d-a,-d),(2,d,d+b),(5,-l,h)]:
        rows['p'+str(j)] = unit[j],x[j]+hi,0
        rows['q'+str(j)] = tuple(-w for w in unit[j]),-x[j]-lo,0
    R = r+E
    check(all(dot(M,y)<=B+w*R for M,B,w in rows.values()))
    check(rows['u6']==((0,0,0,-1,0,0),5,0) and y[3]==-5)
    check(rows['u23']==((0,0,1,-1,2,2),0,3))
    # Three basic certificates from the original dual face.
    parents = [dict(u6=1,u23=1,u24=2,p0=2,q2=1),
               dict(u6=3,u18=1,u24=2,p0=3,p5=3),
               dict(u6=1,u17=1,u18=1,u24=1,p0=2,q2=1)]
    active = [i for i,t in enumerate(pieces) if t==E]
    free = [pair for pair,cost in zip([('u0','p0'),('p0','q0'),('p2','q2'),('p5','q5')],(c,a,b,l+h)) if not cost]
    check(''.join('ABC'[i] for i in active)==pieces_name)
    check(len(free)==m)
    face = {}
    for A in subsets(active):
        if not A:
            continue
        for P in subsets(free):
            lam = Counter()
            for i in A:
                for u,num in parents[i].items():
                    lam[u] += F(num,(9,7,7)[i]*len(A))
            for pair in P:
                lam.update(pair)
            check(all(t>0 for t in lam.values()) and lam['u6']>0)
            check(all(sum(t*rows[u][0][j] for u,t in lam.items())==0 for j in range(6)))
            check(sum(t*rows[u][2] for u,t in lam.items())==1)
            check(-sum(t*rows[u][1] for u,t in lam.items())==R)
            face[frozenset(lam)] = (lam['u6'],lam['u23'])
    check(len(face)==(2**k-1)*2**m)
    return face


def routes(edges):
    paths = []
    def walk(v,seen,path):
        if v=='t':
            paths.append(path)
            return
        for i,(a,b,h) in enumerate(edges):
            if a==v and b not in seen:
                walk(b,seen|{b},path+(i,))
    walk('s',{'s'},())
    costs = [sum(edges[i][2] for i in p) for p in paths]
    check(min(costs)==5)
    shortest = [p for p,d in zip(paths,costs) if d==5]
    patterns = {}
    for family in subsets(shortest):
        if family:
            lam = Counter(i for p in family for i in p)
            patterns[frozenset(lam)] = {i:F(v,len(family)) for i,v in lam.items()}
    # Independent enumeration over all edge subsets. A subset can be a
    # union exactly if its internal shortest paths cover all its edges.
    good = set()
    for A in subsets(range(len(edges))):
        X = frozenset(A)
        if X and X==set().union(*(p for p in shortest if set(p)<=X)):
            good.add(X)
    check(good==set(patterns))
    return len(shortest),patterns

def lift(face,edges,patterns):
    out = set()
    vertices = set(v for a,b,_ in edges for v in (a,b))
    for S,(mu,_) in face.items():
        for J,norm in patterns.items():
            bal = Counter()
            cost = 0
            for i,t in norm.items():
                a,b,h = edges[i]
                bal[a] += mu*t
                bal[b] -= mu*t
                cost += mu*t*h
            check(cost==5*mu)
            check(all(bal[v]=={'s':mu,'t':-mu}.get(v,0) for v in vertices))
            out.add((S-{'u6'})|{'e'+str(i) for i in J})
    check(len(out)==len(face)*len(patterns))
    return len(out)


def witnesses():
    """A list, deliberately retaining different profiles with equal base counts."""
    for name in ['A','B','AB','BC','ABC']:
        for m in range(4 if name in ('BC','ABC') else 5):
            yield name,m,data(name,m)


def parallel(face,n):
    """Construct both labels of the new pairs, then forget row 23."""
    out = set()
    for S,(_,mu) in face.items():
        check((mu>0)==('u23' in S))
        for T in subsets(range(n)):
            if bool(T)!=bool(mu):
                continue
            flow = {i:mu/len(T) for i in T}
            cost = 0
            labels = set()
            for i,value in flow.items():
                left,right = value,value
                w = 1+i%2
                cost += w*left+(3-w)*right
                check(left==right and left>0)
                labels.update((f'left{i}',f'right{i}'))
            check(sum(flow.values())==mu and cost==3*mu)
            out.add((S-{'u23'})|labels)
    return len(out)



def ordered_graphs(n=5):
    """Compare edge-union closure with local incidence over every graph."""
    edges = list(combinations(range(n),2))
    bits = [1<<i for i in range(len(edges))]
    into = [sum(b for b,(i,j) in zip(bits,edges) if j==v) for v in range(n)]
    away = [sum(b for b,(i,j) in zip(bits,edges) if i==v) for v in range(n)]
    # Edge lengths j-i make every source-target route shortest.
    paths = []
    for interior in subsets(range(1,n-1)):
        p = (0,*interior,n-1)
        paths.append(sum(1<<edges.index(e) for e in zip(p,p[1:])))
    legal = [all(bool(X&into[i])==bool(X&away[i]) for i in range(1,n-1))
             for X in range(1<<len(edges))]
    counts = Counter()
    for mask in range(1<<len(edges)):
        closure = {0}
        for p in paths:
            if (mask&p)==p:
                closure |= {X|p for X in closure}
        good = set()
        X = mask
        while X:
            if legal[X]:
                good.add(X)
            X = (X-1)&mask
        check(good==closure-{0})
        check(not good or len(good)%2==1)
        counts[len(good)] += 1
    return {str(i):k for i,k in sorted(counts.items())}


def spectrum(Q):
    return sorted({u*2**m for u in (1,Q,2*Q+1) for m in range(5)}
                  |{u*2**m for u in (3,4*Q+3) for m in range(4)})


def run():
    faces = list(witnesses())
    check(len(faces)==23)
    result = {'profiles':len(faces),'base_supports':sum(len(f) for _,_,f in faces)}
    diamond = [('s','a',1),('a','t',4),('s','b',2),('b','t',3)]
    cases = [('strict',diamond[:3]+[('b','t',4)],1),
             ('equal',diamond,3),
             ('cycle',diamond+[('a','b',2),('b','a',1)],3),
             ('series',[('s','a',1),('s','b',1),('a','m',1),('b','m',1),
                        ('m','c',1),('m','d',2),('c','t',2),('d','t',1)],9)]
    result['row6'] = {}
    for name,edges,expected in cases:
        p,patterns = routes(edges)
        check(len(patterns)==expected)
        counts = [lift(face,edges,patterns) for _,_,face in faces]
        result['row6'][name] = {'shortest':p,'unions':len(patterns),
                                'max':max(counts),'total':sum(counts)}
    result['row23'] = {}
    for n in range(1,6):
        counts = []
        for pieces,m,face in faces:
            actual = parallel(face,n)
            exponent = len(pieces)+(n-1)*('A' in pieces)
            check(actual==(2**exponent-1)*2**m)
            counts.append(actual)
        values = sorted(set(counts))
        check(values==spectrum(2**n-1))
        check(len(values)=={1:14,2:19}.get(n,23))
        check(values[-2:]==[2**(n+5)-16,2**(n+5)-8])
        result['row23'][str(n)] = {'values':values,'total':sum(counts)}
    hist = ordered_graphs()
    result['five_vertices'] = hist
    for Q in {int(i) for i in hist if i!='0'}|set(range(1,512,2)):
        values = {sum(Q if 'u23' in S else 1 for S in face) for _,_,face in faces}
        check(sorted(values)==spectrum(Q))
        check(len(values)=={1:14,3:19}.get(Q,23))
        check(sorted(values)[-2:]==[32*Q+16,32*Q+24])
    return result


if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True,indent=2))
