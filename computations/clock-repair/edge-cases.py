"""Fresh timing inputs for the separate endpoint experiment."""
from random import Random


def cases():
    g = Random(20121998)
    for family in ("spread","repeated","shared","boundary","incompatible","varied"):
        for n in (16,64,256):
            for j in range(6):
                rows = []
                for i in range(n):
                    h = g.randrange(13)
                    w = g.randrange(1,11)
                    s = g.randrange(-n,n+1)
                    c = g.randrange(-3*n,3*n+1)
                    if family == "repeated":
                        s = s % 9 - 4
                    if family == "shared":
                        c = 4*s-9
                    if family == "boundary":
                        c = 20*s + c//4
                    if family == "incompatible" and i<3:
                        c,h,s,w = (0,19,0)[i],0,i,0
                    if family == "varied":
                        w = g.randrange(1,1000)
                    rows.append((c-h,c+h,s,w))
                g.shuffle(rows)
                yield family,n,j,rows,-8,8
