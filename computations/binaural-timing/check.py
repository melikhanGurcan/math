"""Check measured timings separately from unions of timing features."""
import json
from itertools import combinations
from pathlib import Path

D = json.loads(Path(__file__).with_name("indices.json").read_text())
sites = tuple(str(k) for k in range(1, 25) if k not in (4, 10))
if tuple(D) != ("0.0", "2.5", "5.0", "15.0") or any(tuple(v) != sites for v in D.values()):
    raise ValueError("Unexpected angle or channel")
for v in D.values():
    for a in v.values():
        if len(a) != 4 or not all(type(p) is int and 0 <= p < 4336 for p in a):
            raise ValueError("Unexpected timing")
        if any(not 48 <= a[i+1] - a[i] <= 240 for i in (0, 2)):
            raise ValueError("Unexpected separation")
base = D["0.0"]
pairs = tuple(combinations(sites, 2))
supports = [(s,) for s in sites] + list(pairs) + list(combinations(sites, 3))


def translate(v):
    lags = {s: (a[2] - a[0], a[3] - a[1]) for s, a in v.items()}
    def radius(S):
        b = [x for s in S for x in lags[s]]
        return (max(b) - min(b) + 3) // 4
    return dict(common_radius=radius(sites),
                sites_passing_at_two=sum(radius([s]) <= 2 for s in sites),
                pairs_passing_at_two=sum(radius(p) <= 2 for p in pairs),
                pairs_primary_only_at_two=sum(abs(lags[i][0]-lags[j][0]) <= 8 for i,j in pairs))


def radii(rank):
    return [sorted(max(abs(base[s][j]-D["2.5"][s][j]) for j in (i, i+2))
                   for s in sites)[rank-1] for i in (0, 1)]


# Each bit names a candidate subset. A forward test rules out any
# unsupported predicted peak. A reverse test covers each observation.
pool = (1 << len(supports))-1
by_size = [sum(1<<i for i,S in enumerate(supports) if len(S)==k) for k in (1,2,3)]
by_site = {s:sum(1<<i for i,S in enumerate(supports) if s in S) for s in sites}


def compatible(v, r, dims):
    pass_all = [pool] * len(supports)
    for j in dims:
        near = {s:{t for t in sites if abs(base[t][j]-v[s][j]) <= r[j%2]} for s in sites}
        hits = {}
        for s in sites:
            hits[s] = 0
            for t in near[s]:
                hits[s] |= by_site[t]
        for i,S in enumerate(supports):
            available = set()
            for s in S:
                pass_all[i] &= hits[s]
                available.update(near[s])
            for t in sites:
                if t not in available:
                    pass_all[i] &= ~by_site[t]
    return pass_all


def direct(v, r, dims, S, T):
    for j in dims:
        A = [v[s][j] for s in S]
        B = [base[t][j] for t in T]
        for X,Y in ((A,B),(B,A)):
            if any(min(abs(x-y) for y in Y)>r[j%2] for x in X):
                return False
    return True


def report(v,r):
    out = {}
    full = None
    for label,dims in (("both",(0,1,2,3)), ("primary",(0,2)), ("left",(0,1))):
        masks = compatible(v,r,dims)
        if full is None:
            full = masks
        exact = covered = empty = new_false = accepted_false = 0
        by_k = []
        for i,S in enumerate(supports):
            m = masks[i]
            if full[i] & ~m:
                raise ArithmeticError("Unexpected loss on relaxation")
            truth = 1<<i
            new_false += ((m & ~full[i]) & ~truth).bit_count()
            accepted_false += (m & ~truth).bit_count()
            empty += not m
            k = by_size[len(S)-1]
            covered += bool(m & k)
            exact += bool(m) and not (m & ~k)
        for k in by_size:
            by_k.append(sum(bool(m & k) and not m & ~k for i,m in enumerate(masks) if k & (1<<i)))
        for i in range(len(supports)):
            for t in (i, (i*79+41)%len(supports)):
                if bool(masks[i] & (1<<t)) != direct(v,r,dims,supports[i],supports[t]):
                    raise ArithmeticError("Direct test disagrees")
        out[label] = dict(true_support=sum((m>>i)&1 for i,m in enumerate(masks)),
                          true_count=covered, only_true_count=exact, exact_by_size=by_k,
                          empty=empty, false_supports=accepted_false, extra_false=new_false)
    return out


def main():
    choices = {"two_samples":[2,2],"rank_20":radii(20),"maximum":radii(22)}
    return dict(measured={k:translate(v) for k,v in D.items()}, radii=choices,
                synthetic_unions={k:{a:report(D[a],r) for a in ("5.0","15.0")}
                                  for k,r in choices.items()})


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
