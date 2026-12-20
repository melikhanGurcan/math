"""The fixed input panel for lp-time.py. Only standard Python is needed."""
from random import Random

FAMILIES = ("distinct", "mixed", "aligned", "boundary", "fixed")
SIZES = (8,32,128,256)


def cases():
    g = Random(192012)
    for family in FAMILIES:
        for n in SIZES:
            for j in range(6):
                lo, hi = -16,16
                rows = []
                for i in range(n):
                    c,h,w = g.randint(-150,150),g.randint(0,9),g.randint(1,8)
                    s = i-n//2
                    if family == "mixed":
                        s = g.randint(-4,4)
                        if i % 5 == 0:
                            w = 0
                            c = 2 - 3*s
                        elif i % 7 == 0:
                            h = -2
                    if family == "aligned":
                        c = 2 - 3*s
                    if family == "boundary":
                        lo,hi = (0,0) if j % 2 else (-1,1)
                        c += 5*s
                    if family == "fixed" and i < 3:
                        c,h,s,w = (0,8,0)[i],0,i,0
                    rows.append((c-h,c+h,s,w))
                if family == "mixed":
                    rows[-1] = rows[0]
                g.shuffle(rows)
                yield family,n,j,rows,lo,hi


def stress():
    for m in (2,4,8,12,16,20,24,32,48,64):
        u = m*m*3**m
        yield m, ([(0,0,0,0)] + [(-(m+1)*u,-j*j*3**(m-j),j,j*3**(m-j))
                                    for j in range(1,m+1)]+[(0,0,m+1,0)]), -u, u
