"""Exact supports for signed perturbations of the fifth row in each block."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd
import json


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def balances(ts):
    m = len(ts)
    for i, t in enumerate(ts):
        a, b = t.numerator, t.denominator
        for x, y, z, w, v in [(1, 1, -1, -1, 1), (0, 2*b, b, -b, -a)]:
            row = [0] * (3*m + 2)
            row[2*i:2*i+4] = x, y, z, w
            row[2*m+2+i] = v
            yield [(j, u) for j, u in enumerate(row) if u]


def validate(ts, mask, u):
    m = len(ts)
    require(len(u) == 3*m+2 and all(x >= 0 for x in u) and sum(u) > 0, "mass")
    require(sum(1 << i for i, x in enumerate(u) if x) == mask, "support")
    for i, t in enumerate(ts):
        a, b, c, d = u[2*i:2*i+4]
        e = u[2*m+2+i]
        require(c+d == a+b+e and d-c == 2*b-t*e, "balance")


def cone(ts):
    """Intersect the orthant with hyperplanes, retaining primitive integer rays."""
    n = 3*len(ts)+2
    rays = {1 << i: tuple(int(i == j) for j in range(n)) for i in range(n)}
    for row in balances(ts):
        pos, neg, candidates = [], [], {}
        for mask, u in rays.items():
            x = sum(k*u[j] for j, k in row)
            if x == 0:
                candidates[mask] = u
            else:
                (pos if x > 0 else neg).append((mask, u, x))
        for r, u, x in pos:
            for s, v, y in neg:
                candidates.setdefault(r | s, (u, v, x, y))
        rays = {}
        for mask in sorted(candidates, key=int.bit_count):
            if any(s & mask == s for s in rays):
                continue
            data = candidates[mask]
            if isinstance(data[0], int):
                rays[mask] = data
            else:
                u, v, x, y = data
                w = tuple(x*b-y*a for a, b in zip(u, v))
                f = gcd(*w)
                rays[mask] = tuple(z//f for z in w)
    for mask, u in rays.items():
        validate(ts, mask, u)
    return rays


def unions(minimal):
    masks = {0}
    for m in minimal:
        masks |= {s | m for s in masks}
    return masks - {0}


# States 0..4 label {0}, (0,1/2), {1/2}, (1/2,1), {1}. None is the zero pair.
PAIR = {None: 0, 0: 1, 1: 3, 2: 3, 3: 3, 4: 2}


def next_states(s, paid, t):
    g = (1-F(t))/2
    # Outside the unit interval use -1 and 5 for the two open tails.
    j = -1 + sum(int(g >= c) + int(g > c) for c in (0, F(1, 2), 1))
    if s is None:
        return [None] if not paid else ([j] if j in PAIR else [])
    h = (2, 3, 4, 5, 5)[s]
    if not paid:
        return [h] if h in PAIR else []
    lo, hi = sorted((j, h))
    if lo == hi:
        return [lo] if lo in PAIR else []
    return [i for i in range(5) if lo < i < hi or (i % 2 and i in (lo, hi))]


def paths(ts):
    frontier = {(s, pair) for s, pair in PAIR.items()}
    for i, t in enumerate(ts):
        frontier = {(r, mask | (PAIR[r] << (2*i+2)) | (paid << (2*len(ts)+2+i)))
                    for s, mask in frontier for paid in (0, 1)
                    for r in next_states(s, paid, t)}
    return {mask for _, mask in frontier if mask}


def formula(m):
    answer = {}
    for k in range((m+1)//3+1):
        r = m+1-3*k
        answer[2*m+1-k] = sum(2**(r-2*j)*comb(k+j, k)*comb(k+r-2*j, k)
                              for j in range(r//2+1))
    return answer


def negative_tests(u):
    tests = [(2, 0, u, "wrong mask"), (1, 21, u, "changed coefficient"),
             (2, 21, tuple(-v for v in u), "negative weights"),
             (2, 0, (0,)*5, "zero vector"), (2, 21, u[:-1], "truncation")]
    rejected = []
    for t, mask, weights, name in tests:
        try:
            validate([t], mask, weights)
        except ArithmeticError:
            rejected.append(name)
    require(len(rejected) == len(tests), "rejection")
    return rejected


def run():
    # Two probes in each open interval, including equal-direction coincidences.
    probes = [(-2, -1, F(-1, 2), 0, F(1, 2), 1, 2),
              (F(-4, 3), -1, F(-7, 8), 0, F(1, 6), 1, F(12, 11))]
    extra = ["ADE", "DE", "BDE CDE", "BDE CDE", "BDE CDE", "BDE CE", "ACE BCE BDE"]
    single = {}
    for t, row in zip(probes[0], extra):
        words = sorted("".join(c for j, c in enumerate("ABCDE") if mask >> j & 1)
                       for mask in cone([t]))
        require(words == sorted(["ABD", "ACD"] + row.split()), "one block")
        single[str(t)] = words

    summary = []
    for m in range(1, 4):
        count = rays = feasible = 0
        families = {}
        for case in product(range(7), repeat=m):
            reference = None
            for probe in probes:
                ts = tuple(probe[j] for j in case)
                found = cone(ts)
                all_masks = unions(found)
                require(all_masks == paths(ts), "state recursion")
                require(reference is None or reference == set(found), "parameter cell")
                reference = set(found)
                count += 1
                rays += len(found)
                feasible += len(all_masks)
            families[case] = frozenset(reference)
        for prefix in product(range(7), repeat=m-1):
            require(len({families[prefix + (k,)] for k in (2, 3, 4)}) == 1, "terminal")
        separate = [len({families[(6,)*i + (k,) + (6,)*(m-i-1)] for k in range(7)})
                    for i in range(m)]
        require(separate == [7]*(m-1)+[5], "distinguishing context")
        summary.append(dict(blocks=m, matrices=count, minimal=rays, all_supports=feasible,
                            distinct_with_other_coefficients_two=separate))

    # Distinct coefficients very close to the boundary, large, and moderate.
    pool = [F(10**18+1, 10**18), 10**12, F(4, 3), F(7, 6), F(5, 2), 3, F(41, 40)]
    stable = []
    for m in range(1, len(pool)+1):
        base = cone([2]*m)
        changed = cone(pool[:m])
        require(base.keys() == changed.keys(), "stable supports")
        histogram = Counter(mask.bit_count() for mask in changed)
        require(histogram == formula(m), "size distribution")
        if m <= 4:
            require(unions(changed) == paths(pool[:m]), "mixed chain")
        all_a = sum(1 << (2*i) for i in range(m+1)) | (((1 << m)-1) << (2*m+2))
        require(all_a in changed, "all A")
        for i in range(m):
            at_wall = pool[:m]
            at_wall[i] = 1
            boundary = cone(at_wall)
            available = 0
            for mask in boundary:
                if mask & all_a == mask:
                    available |= mask
            require(available != all_a, "wall")
        stable.append(dict(blocks=m, sizes=dict(sorted(histogram.items())),
                           primitive_vectors_changed=sum(u != base[s] for s, u in changed.items()),
                           boundary_tests=m))

    # At the first coefficient's zero wall, fix the second coefficient to 2.
    two = []
    for t in (F(-1, 2), 0, F(1, 2)):
        masks = cone([t, 2])
        special = sorted(mask for mask in masks if mask & 3 == 0 and mask & 128 == 0)
        two.append(special)
    require(two == [[], [108], [124]], "zero wall")
    return dict(single=single, representatives=[[str(t) for t in v] for v in probes],
                cells=summary, positive_parameters=[str(t) for t in pool],
                stable=stable, zero_wall=two, rejected=negative_tests(cone([2])[21]))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
