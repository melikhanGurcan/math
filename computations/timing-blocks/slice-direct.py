"""Independent reverse scans and interpolation checks. Requires NumPy."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import json
import numpy as np


def require(x):
    if not x:
        raise ValueError("Slice mismatch")


def read(name):
    return json.loads(Path(__file__).with_name(name+".json").read_text(encoding="utf8"))


def table(record, cells, continuous):
    keys = [-500]+sorted(map(int,cells["changes"]))
    require(keys[-1]==500 and 0 in keys)
    labels = [list(cells["first"])]
    for time in keys[1:]:
        y = labels[-1].copy()
        for i,x in cells["changes"][str(time)]:
            y[i] = x
        labels.append(y)
    for t,s in record["labels"].items():
        x = 100*int(t)
        if -500<=x<=500:
            require("".join(labels[np.searchsorted(keys,x,side="right")-1])==s)
    if not continuous:
        grid = list(range(-500,501,100))
        labels = [labels[np.searchsorted(keys,x,side="right")-1] for x in grid]
        keys = grid
    return keys,np.asarray(labels)


def backward(rows,z,form):
    # Suffix sums G. At each possible first cut find the cheapest
    # completion among all strictly later second cuts, for each middle row.
    a,b,c,d = form
    require(16*len(z)*sum(map(abs,form))<2**63 and set(z)<={-1,0,1})
    cost = (rows=="O")*(a+c*z)+(rows=="S")*(b+d*z)
    g = np.zeros((len(rows),len(z)+1),dtype=np.int64)
    g[:,:-1] = np.cumsum(cost[:,::-1],axis=1)[:,::-1]
    begin = np.min(g[:,0,None]-g,axis=0)
    tail = np.min(g,axis=0)-g
    completion = np.minimum.accumulate(tail[:,:0:-1],axis=1)[:,::-1]
    return int(np.min(begin[:-1]+g[:,:-1]+completion))


def observed(rows,z,path):
    t,u,i,j,k = path
    require(all(type(x) is int for x in path) and 0<=t<u<=len(z))
    require(all(0<=v<len(rows) for v in (i,j,k)))
    y = np.concatenate([rows[i,:t],rows[j,t:u],rows[k,u:]])
    o,s = z[y=="O"],z[y=="S"]
    return [len(o),len(s),int(o.sum()),int(s.sum())]


def avg(data):
    a,b,x,y = data
    return Q(x,a),Q(y,b)


def contrast(data):
    x,y = avg(data)
    return x-y


def scale(f):
    q = lcm(*(x.denominator for x in f))
    return [int(x*q) for x in f],q


def ranges(samples,rec,minimum):
    cost = [(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(1,1,0,0),(-1,-1,0,0)]
    require(len(rec["counts"])==6)
    for f,hit in zip(cost,rec["counts"]):
        require(hit[0]==minimum(f)==sum(x*y for x,y in zip(f,samples(hit[1:]))))
    a,b,c,d,e,f = [x[0] for x in rec["counts"]]
    if min(a,c)==0:
        require(rec["status"]=="empty class possible")
        return []
    pairs = [(n,m) for n in range(a,1-b) for m in range(c,1-d) if e<=n+m<=-f]
    nums = {Q(n,m) for n,m in pairs}
    require(len(pairs)==rec["pairs"] and len(nums)==rec["ratios"])
    require([min(nums),max(nums)]==list(map(Q,rec["span"])))
    return pairs


def lower(record,pairs,centres,anchors):
    # Exact chord evaluation directly at each retained integer pair.
    lo,hi = map(Q,record["span"])
    levels = []
    for intervals,num in [(1,1),(1,4),(2,4),(4,4),(8,4)]:
        win = None
        for n,m in pairs:
            r = Q(n,m)
            place = intervals*(r-lo)/(hi-lo) if hi>lo else Q(0)
            k = min(intervals-1,int(place))
            t = place-k
            require(0<=t<=1)
            l,u = k*(8//intervals),(k+1)*(8//intervals)
            value = max(centres[j][0]-centres[j][1]+
                        ((1-t)*anchors[j][l]+t*anchors[j][u])/n for j in range(num))
            if win is None or value<win[0]:
                win = (value,n,m)
        levels.append([str(win[0]),*win[1:]])
    require(levels==record["levels"])
    result = [Q(x[0]) for x in levels]
    require(result==sorted(result))
    return result


def primary(record,samples,minimum,nominal,prior):
    pairs = ranges(samples,record,minimum)
    if not pairs:
        return []
    midpoint = sum(avg(nominal))/2
    centres = [(midpoint,midpoint),avg(nominal),avg(prior),(Q(-1),Q(1))]
    l,u = map(Q,record["span"])
    anchors = []
    for (a,b),row in zip(centres,record["anchors"],strict=True):
        require([a,b]==list(map(Q,row["centres"])) and len(row["minima"])==9)
        mins = []
        for i,hit in enumerate(row["minima"]):
            r = ((8-i)*l+i*u)/8
            f,d = scale([-a,r*b,1,-r])
            val = Q(hit[0])
            n,m,v,w = samples(hit[1:])
            require(val==Q(minimum(f),d)==v-a*n+r*(b*m-w))
            mins.append(val)
        anchors.append(mins)
    return lower(record,pairs,centres,anchors)


def synthetic(data):
    cases = {
        "odd": (["OOOOSSSS"+"SX"*6,"OOOOSSSS"+"XO"*6],[1]*4+[-1]*4+[1,-1]*6,False),
        "mixture": (["OOSSSSXXXXXXSS","XXXXXXOOOOSSOO","OOOOXXSSSSXXXX"],[1]*6+[-1]*6+[0]*2,True),
        "reversal": (["OSSOS","SOSOO"],[-1,-1,-1,0,0],False),
        "single_ratio": (["OS","SO"],[1,-1],True),
        "empty": (["OS","XX"],[1,-1],False)
    }
    require(set(data)==set(cases))
    for key,(strings,scores,constant) in cases.items():
        rows,z = np.array(list(map(list,strings))),np.array(scores)
        def sample(path):
            require(not constant or len(set(path[2:]))==1)
            return observed(rows,z,path)
        obs = [sample([t,u,i,j,k]) for t in range(len(z)) for u in range(t+1,len(z)+1)
               for i,j,k in product(range(len(rows)),repeat=3) if not constant or i==j==k]
        rec = data[key]
        low = min(contrast(v) for v in obs if min(v[:2])>0)
        require(rec["schedules"]==len(obs) and low==Q(rec["exact_defined"]))
        def minimum(f):
            return min(sum(a*b for a,b in zip(v,f)) for v in obs)
        nominal = sample([0,len(z),0,0,0])
        levels = primary(rec,sample,minimum,nominal,nominal)
        if levels:
            require(levels[-1]<=low)
        if key=="odd":
            require(low==levels[-1]==Q(1,7))
        if key=="mixture":
            require(low==Q(1,3) and levels[-1]<=Q(-1,2))


def refined(record,keys,rows,z):
    def sample(path):
        return observed(rows,z,path)
    witness = record["witness"]
    fixed = sample(witness[1:])
    require(record["statistics"]==fixed and contrast(fixed)==Q(witness[0]))
    require(record["offsets"]==[keys[i] for i in witness[3:]])
    a,b = avg(fixed)
    used = set()
    def validate(f,hit):
        used.add(tuple(f))
        require(all(type(x) is int for x in f+hit))
        require(sum(c*y for c,y in zip(f,sample(hit[1:])))==hit[0]==backward(rows,z,f))
    for form,hit in zip(([1,0,0,0],[-1,0,0,0],[0,1,0,0],[0,-1,0,0]),record["counts"],strict=True):
        validate(form,hit)
    p,q,c,d = [v[0] for v in record["counts"]]
    require(min(p,c)>0)
    l,r,u = Q(p,-d),Q(fixed[0],fixed[1]),Q(-q,c)
    require(l<=r<=u and list(map(Q,record["ratios"]))==[l,r,u])
    def probe(raw,ratio,h):
        f,y = raw
        require(f==scale([-a-h,ratio*(b+h),1,-ratio])[0])
        validate(f,y)
        return y[0]
    start = keys.index(0)
    previous = sample([0,len(z),start,start,start])
    for f,hit in record["descent"]:
        aa,bb = avg(previous)
        rr = Q(previous[0],previous[1])
        require(f==scale([-aa,rr*bb,1,-rr])[0])
        validate(f,hit)
        nxt = sample(hit[1:])
        require(hit[0]<0 and contrast(nxt)<contrast(previous))
        previous = nxt
    require(previous==fixed)
    require(probe(record["base"],r,0)==0)
    for side,ratio,orientation in zip(record["sides"],(l,u),(-1,1),strict=True):
        shift = Q(side["shift"])
        require(shift*orientation>=0)
        old = Q(0)
        for raw in side["violations"]:
            require(probe(raw,ratio,old)<0)
            n,m,v,w = sample(raw[1][1:])
            slope = ratio*m-n
            require(slope*orientation>0)
            old = (a*n-v+ratio*(w-b*m))/slope
        require(old==shift and probe(side["outer"],ratio,shift)>=0)
        require(probe(side["inner"],r,shift)==0)
    require(record["scans"]+len(record["descent"])==len(used))
    return record["scans"]


def main():
    main, extra, short, prior, earlier, data, cells = map(read,
        ("slice-full","slice-refine","slice","sign-full","double-full","features","cells"))
    require(short["synthetic"]==main["synthetic"])
    synthetic(main["synthetic"])
    ctrl = extra["control"]
    require(ctrl["outcomes"]==[[2,2,-2,1],[3,1,-2,1]])
    require(ctrl["stationary"][1][0]==0 and
            contrast(ctrl["outcomes"][0])>contrast(ctrl["outcomes"][1]))
    groups = {"single":["ES2011a"],"earlier":["ES2006a","ES2008a","IS1004a","IS1005a","TS3007a","TS3008a"]}
    for domain in ("continuous","grid"):
        gains = [0]*4
        tight = [0]*5
        total = scans = pairs = shifted = updates = 0
        for group,names in groups.items():
            for name in names:
                keys,rows = table(data[name],cells[name],domain=="continuous")
                for q in ("10","8"):
                    z = np.array([{"-":-1,"0":0,"+":1}[x] for x in data[name]["scores"][q]],dtype=np.int64)
                    obs = lambda path:observed(rows,z,path)
                    rec = main[group][name][q][domain]
                    proof = extra[group][name][q][domain]
                    old = prior[group][name][q][domain+"2000"]
                    j = keys.index(0)
                    vals = primary(rec,obs,lambda f:backward(rows,z,f),
                                   obs([0,len(z),j,j,j]),obs(old["observed"][1]))
                    if old["margin"] is not None:
                        require(vals[0]>=Q(old["margin"]))
                    require(proof["witness"][0]==rec["witness"][0]==str(contrast(obs(rec["witness"][1:]))))
                    value = Q(proof["witness"][0])
                    require(vals[-1]<=value and (value>0)==(old["margin"] is not None))
                    if domain=="grid":
                        tab = earlier[group][name][q]["grid"]["profiles"]
                        require(value==Q(next(x[3][0][0][0] for x in tab if x[0]==4000)))
                    scans += refined(proof,keys,rows,z)
                    updates += len(proof["descent"])
                    shifted += int(any(Q(x["shift"])!=0 for x in proof["sides"]))
                    total += 1
                    pairs += rec["pairs"]
                    for i,v in enumerate(vals):
                        tight[i] += int(v==value)
                        if i:
                            gains[i-1] += int(v>vals[i-1])
        print(domain,"series",total,"pairs",pairs,"primary",42*total,
              "gains",gains,"tight",tight,"follow-up",scans,"shifted",shifted,"updates",updates)


if __name__=="__main__":
    main()
