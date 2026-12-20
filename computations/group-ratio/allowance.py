"""Inverse budget. The cross-check scans EVERY endpoint at both sides of the cut."""
import json
from math import comb


def require(test, context):
    if not test:
        raise ValueError(context)


def capacity(n, t, k):
    if k == 0:
        return 0
    return max(n-1 + comb(2*k-1, 2), k*(n-k)+comb(k,2),
               comb(min(n,2*k+1),2) if t <= 2*k+1 else 0)


def threshold(n, t):
    require(2 <= t <= n, (n,t))
    p = max(t-1,comb(t-1,2))
    q = capacity(n,t,t//2)
    i, j = 0, t//2+1
    while i+1 < j:
        m = (i+j)//2
        if capacity(n,t,m) <= p:
            i = m
        else:
            j = m
    return p, q, i


def allowance(n,t,a,z):
    require(a >= 1 and z >= 1, (a,z))
    p, q, j = threshold(n,t)
    d = (z-1)*p-a*q
    return max(0,d+(t+1)//2,(d+t-1-j)//2)


def enumerate_worst(n,t,a,h):
    # Directly evaluate the unshortened expression of Section 8.
    def size(k):
        if k <= 0:
            return 0
        c = [n-1+(2*k-1)*(k-1), n*(n-1)//2-(n-k)*(n-k-1)//2]
        if 2*k+1 >= t:
            u = min(n, 2*k+1)
            c.append(u*(u-1)//2)
        return max(c)
    paid = size(t//2)*a
    worst = 1
    for y in range((t+1)//2,t):
        v = max(t-1,(t-1)*(t-2)//2,size(t-y-h-1))
        worst = max(worst, 1 + (paid+h-y+v-1)//v)
    return worst


def main():
    count = positive = 0
    for n in range(2,53):
        for t in range(2,n+1):
            for a in (1,2,5,13):
                minimum = enumerate_worst(n,t,a,1)
                for z in sorted({1,minimum-1,minimum,minimum+1,minimum+3,minimum+100}):
                    h = allowance(n,t,a,z)
                    ctx = (n,t,a,z,h)
                    require(enumerate_worst(n,t,a,h+1) > z, ctx)
                    if h:
                        require(enumerate_worst(n,t,a,h) <= z,ctx)
                        positive += 1
                    count += 1
    cases = []
    for n,t,a,z in [(3,2,2,11),(18,9,2,6),(18,9,2,5),(100,4,1,67)]:
        h = allowance(n,t,a,z)
        cases.append(dict(n=n,t=t,a=a,z=z,h=h,
                          next_groups=enumerate_worst(n,t,a,h+1)))
    print(json.dumps(dict(count=count,positive=positive,examples=cases),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
