"""Deterministic integer windows for the long panel."""
from random import Random


def cases():
    rng = Random(209698391)
    for family in ('distinct', 'clustered', 'shared', 'edge', 'fixed', 'heterogeneous'):
        for n in (256, 512, 1024):
            for j in range(5):
                rows = []
                for i in range(n):
                    slope = i - n//2
                    mid = rng.randint(-2*n, 2*n)
                    half = rng.randrange(10)
                    rate = rng.randint(1, 9)
                    if family == 'clustered':
                        slope = rng.randrange(-7, 8)
                    elif family == 'shared':
                        mid = 7 - 3*slope
                    elif family == 'edge':
                        mid += 21*slope
                    elif family == 'fixed' and i < 3:
                        mid, half, slope, rate = (0, 27, 0)[i], 0, i, 0
                    elif family == 'heterogeneous':
                        slope = rng.randint(-n, n)
                        rate = rng.randint(1, 500)
                    rows.append((mid-half, mid+half, slope, rate))
                rng.shuffle(rows)
                yield family, n, j, rows, -9, 9
