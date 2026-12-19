"""Exact support counts for all attainable active-set and zero-penalty patterns."""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


# Read the published matrix entries without executing the profile program.
source = Path(__file__).resolve().parents[1] / "full-delay-axis" / "profile.py"
names = ("N", "D", "H", "W", "J")
data = {a.targets[0].id: ast.literal_eval(a.value)
        for a in ast.parse(source.read_text(encoding="utf-8")).body
        if isinstance(a, ast.Assign) and isinstance(a.targets[0], ast.Name)
        and a.targets[0].id in names}
N, D, H, W, J = (data[k] for k in names)
require(len(N) == len(D) == len(H) == len(W) == 13 and J == 9, "model")
original = [tuple(s*x for x in n) for n in N for s in (-1, 1)]
weights = [w for w in W for _ in range(2)]
held = (0, 2, 5)
# The six original rows permitted by the face theorem, plus all six sides.
indices = (0, 6, 17, 18, 23, 24)
labels = tuple(map(str, indices)) + tuple(f"{c}{j}" for j in held for c in "pq")
rows = [original[i] for i in indices] + [
    tuple(s*int(i == j) for i in range(6)) for j in held for s in (1, -1)]
masses = [weights[i] for i in indices] + [0]*6


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def positive_null(s):
    """Return the unique positive dependence up to scale, if nullity is one."""
    # A minimal positive dependence has every proper subset independent.
    # Fix the final coefficient at 1 and solve for the preceding ones.
    n = len(s) - 1
    a = [[Q(rows[i][j]) for i in s] for j in range(6)]
    for k in range(n):
        z = next((i for i in range(k, 6) if a[i][k]), None)
        if z is None:
            return None
        a[k], a[z] = a[z], a[k]
        a[k] = [v/a[k][k] for v in a[k]]
        for i in range(6):
            if i != k and a[i][k]:
                a[i] = [x-a[i][k]*y for x, y in zip(a[i], a[k], strict=True)]
    if any(row[n] for row in a[n:]) or any(row[n] >= 0 for row in a[:n]):
        return None
    return tuple(-row[n] for row in a[:n]) + (Q(1),)


def circuits():
    rays = []
    for size in range(1, 8):
        for s in combinations(range(12), size):
            w = positive_null(s)
            if w is None:
                continue
            require(all(dot(w, [rows[i][j] for i in s]) == 0 for j in range(6)), "balance")
            mass = dot(w, [masses[i] for i in s])
            rays.append((s, w, mass))
    return rays


def sample(r, d, h, a, b, ell):
    """Check the primal point and list right sides of the selected rows at radius zero."""
    t = 10*r-5
    center = (Q(118, 27)-89*r/9, Q(170, 27)-109*r/9, Q(155, 27)-97*r/9,
              -5, 2*r-Q(4, 3), 44*r/9-Q(109, 27))
    require(Q(7, 60) <= r <= Q(7, 6) and 0 < d <= center[0]+10, "domain")
    right = [H[j]+s*(D[j]-(t if j == J else 0)) for j in range(13) for s in (-1, 1)]
    extra = (d/3, (3*d-3*h-2*r)/7, (3*d-8*r)/7)
    rise = max(extra)
    radius = r + rise
    z = min(h, 2*r, max(0, 2*(d-3*r)/9))
    v = d-3*rise-z
    delta = (-d, -3*v-z, d, 0, v, z)
    x = [c+y for c, y in zip(center, delta, strict=True)]
    upper = (center[0]-d, center[2]+d+b, center[5]+h)
    lower = (center[0]-d-a, center[2]+d, center[5]-ell)
    require(all(low <= x[i] <= high for i, low, high in zip(held, lower, upper, strict=True)),
            "box")
    for i, normal in enumerate(original):
        gap = right[i] + weights[i]*radius - dot(normal, x)
        require(gap >= 0 and (gap > 0 or i in indices), f"gap {i}")
    rhs = [right[i] for i in indices] + [y for u, l in zip(upper, lower, strict=True)
                                          for y in (u, -l)]
    active = "".join(c for c, e in zip("ABC", extra, strict=True) if e == rise)
    free = (center[0]+10-d == 0, a == 0, b == 0, ell+h == 0)
    return active, free, radius, rhs


def tally(rays, key, mask, params):
    active, free, radius, rhs = sample(*params)
    require((active, free) == (key, mask), "classification")
    good, zero = [], []
    for s, w, mass in rays:
        gap = mass*radius + dot(w, [rhs[i] for i in s])
        require(gap >= 0, "dual bound")
        if gap == 0:
            (good if mass else zero).append(frozenset(s))
    k, m = len(key), sum(mask)
    require((len(good), len(zero)) == (k, m), "ray counts")
    # Positive sums realize all unions. At least one term needs positive radius mass.
    family = {frozenset().union(*selected)
              for n in range(1, k+m+1) for selected in combinations(good+zero, n)
              if any(v in good for v in selected)}
    require(len(family) == (2**k-1)*2**m, "support count")
    require({s for s in family if not any(x < s for x in family)} == set(good), "minimal")
    best = min(len(s) for s in family)
    model = min(sum(i < 6 for i in s) for s in family)
    require((model, best) == ((4, 6) if key == "C" else (3, 5)), "minimum")
    require(sum(len(s) == best for s in family) == 1+int("A" in key and "B" in key),
            "shortest total count")
    return {"pieces": active, "free": "".join(str(int(x)) for x in free),
            "supports": len(family), "by_total_size": dict(sorted(Counter(map(len, family)).items()))}


def run():
    # Dimensionless ratios d/r and h/r make the cap independent of the pieces.
    ratios = {"A": (Q(5, 2), 1), "B": (10, 1), "C": (14, 3),
              "AB": (Q(15, 2), 1), "AC": (12, 3), "BC": (14, 2), "ABC": (12, 2)}
    flat = {"A": (Q(5, 2), 0), "B": (4, 0), "AB": (3, 0)}
    rays = circuits()
    cases = []
    for flat5, table in enumerate((ratios, flat)):
        for key, (v, y) in table.items():
            for cap, fixed0, fixed2 in product((0, 1), repeat=3):
                r = Q(388)/(267+27*v) if cap else Q(7, 60)
                params = (r, r*v, r*y, 1-fixed0, 1-fixed2, 1-flat5)
                cases.append(tally(rays, key, (cap, fixed0, fixed2, flat5), params))
    require(len(cases) == 80 and max(c["supports"] for c in cases) == 56, "range")
    require(tally(rays, "ABC", (1, 1, 1, 0),
                  (Q(388, 591), Q(388, 591)*12, Q(388, 591)*2, 0, 0, 0))["supports"] == 56,
            "sharpness")
    print(json.dumps({"circuits": [[labels[i] for i in s] for s, _, _ in rays],
                      "patterns": len(cases), "maximum": 56, "cases": cases}, indent=2))


if __name__ == "__main__":
    run()
