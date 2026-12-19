"""Exact size distribution of inclusion-minimal row covers on a pentagon chain."""

from collections import Counter
from itertools import product
from math import comb, gcd
import json


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def formula(m):
    """Map support size to the number of inclusion-minimal covers."""
    if m < 0:
        raise ValueError("length must be nonnegative")
    answer = {}
    for k in range((m + 1) // 3 + 1):
        r = m + 1 - 3 * k
        answer[2 * m + 1 - k] = sum(
            comb(k + j, k) * comb(k + r - 2 * j, k) * (1 << (r - 2 * j))
            for j in range(r // 2 + 1)
        )
    return answer


def transfer(limit):
    """Four states, indexed further by the number of completed ACB triples."""
    neutral, last_a, last_ac, pending = Counter({0: 1}), Counter(), Counter(), Counter()
    for m in range(limit + 1):
        # A pending C must be followed by B. A B following AC marks one triple.
        neutral, last_a, last_ac, pending = (
            neutral + pending + Counter({k + 1: v for k, v in last_ac.items()}),
            neutral + last_a + last_ac,
            last_a,
            neutral + last_ac,
        )
        yield {2 * m + 1 - k: v for k, v in (neutral + last_a + last_ac).items()}


def cuts(m):
    """Independent edge construction. The pair at i has indices 2i and 2i+1."""
    pairs = {3 << (2 * i) for i in range(m + 1)}
    base = 2 * (m + 1)
    for i in range(m):
        ring = [2 * i + j for j in range(4)] + [base + i]
        for j, v in enumerate(ring):
            pairs.add((1 << v) | (1 << ring[(j + 1) % 5]))
    require(len(pairs) == 4 * m + 1, "pair count")
    triples = [7 << (base + i) for i in range(m - 2)]
    return sorted(pairs) + triples


def minimal(mask, edges):
    """A private edge for every chosen row is equivalent to inclusion-minimality."""
    private = 0
    for edge in edges:
        hit = mask & edge
        if hit == 0:
            return False
        if hit.bit_count() == 1:
            private |= hit
    return private == mask


def language(w):
    return "AB" not in w and all(
        (j > 0 and w[j - 1] == "A") or (j + 1 < len(w) and w[j + 1] == "B")
        for j, letter in enumerate(w) if letter == "C"
    )


# Each entry is six times (next scale, extra weight) per unit of current scale.
STEPS = {"AA": (12, 6), "AC": (3, 0), "BA": (24, 18), "BB": (8, 2),
         "BC": (6, 6), "CA": (36, 24), "CB": (12, 0), "CC": (9, 6)}


def lift(w):
    """Positive scalar multiple of the normalized vector, using only integers."""
    m = len(w) - 1
    scale = 6 ** m
    u = []
    extra = []
    for j, p in enumerate(w):
        u.extend((scale if p != "B" else 0, scale if p != "A" else 0))
        if j < m:
            ratio, tip = STEPS[w[j:j + 2]]
            require(scale % 6 == 0, "inexact division")
            extra.append(scale // 6 * tip)
            scale = scale // 6 * ratio
    return u + extra


def equations(m):
    """Two balance equations per block followed by total mass."""
    out = []
    for i in range(m):
        for coefficients in [(1, 1, -1, -1, 1), (0, 2, 1, -1, -2)]:
            row = [0] * (3 * m + 2)
            row[2 * i:2 * i + 4] = coefficients[:4]
            row[2 * m + 2 + i] = coefficients[4]
            out.append(row)
    return out + [[1] * (3 * m + 2)]


def full_column_rank(matrix):
    """Integer elimination. Row reductions preserve rank over the rationals."""
    a = [row[:] for row in matrix]
    for c in range(len(a[0])):
        pivot = next((j for j in range(c, len(a)) if a[j][c]), None)
        if pivot is None:
            return False
        a[c], a[pivot] = a[pivot], a[c]
        for j in range(c + 1, len(a)):
            if a[j][c]:
                p, q = a[c][c], a[j][c]
                v = [p * a[j][i] - q * a[c][i] for i in range(c + 1, len(a[0]))]
                d = gcd(*v) or 1
                a[j][c:] = [0] + [x // d for x in v]
    return True


def small(m, counts):
    """Enumerate every row subset, then independently enumerate every word."""
    edges = cuts(m)
    masks = 1 << (3 * m + 2)
    brute = {s for s in range(masks) if minimal(s, edges)}
    wr = set()
    matrix = equations(m)
    for letters in product("ABC", repeat=m + 1):
        w = "".join(letters)
        if not language(w):
            continue
        u = lift(w)
        require(min(u) >= 0 and sum(u) > 0, "nonnegative normalization")
        require(all(sum(a * b for a, b in zip(u, row)) == 0 for row in matrix[:-1]),
                "balance")
        active = [i for i, v in enumerate(u) if v]
        require(full_column_rank([[row[i] for i in active] for row in matrix]),
                "normalization did not give a unique vector")
        s = sum(1 << i for i in active)
        require(s not in wr, "duplicate support")
        require(len(active) == 2 * m + 1 - w.count("ACB"), "support formula")
        wr.add(s)
    require(wr == brute, "different sets of supports")
    require(Counter(s.bit_count() for s in brute) == counts, "multiplicities")
    return {"m": m, "masks": masks, "words": 3 ** (m + 1), "verified_vectors": len(wr)}


def main():
    limit = 180
    examples, checks = [], []
    # Empty word contributes the constant 1 to the generating function.
    totals = [1]
    for m, actual in enumerate(transfer(limit)):
        expected = formula(m)
        require(actual == expected, "formula and automaton")
        q, r = divmod(m, 3)
        require(min(actual) == (5 * m + 4) // 3 and max(actual) == 2 * m + 1,
                "range endpoints")
        require(set(actual) == set(range(min(actual), max(actual) + 1)), "gap")
        require(actual[min(actual)] == [2 * q + 2, (q + 1) * (2 * q + 5), 1][r],
                "shortest multiplicity")
        require(actual[max(actual)] == (1 << (m + 3)) // 3, "largest multiplicity")
        totals.append(sum(actual.values()))
        if m >= 2:
            require(totals[-1] == 2 * totals[-2] + totals[-3] - totals[-4],
                    "total recurrence")
        if m <= 6:
            checks.append(small(m, actual))
        if m in (0, 1, 2, 3, 4, 5, 6, 10, 60):
            examples.append({"m": m, "total": totals[-1],
                             "by_size": sorted(actual.items())})
    report = {
        "definition": "inclusion-minimal covers of the pair-and-triple system",
        "maximum_m_checked_by_transfer": limit,
        "direct_checks": checks,
        "row_masks_total": sum(item["masks"] for item in checks),
        "words_total": sum(item["words"] for item in checks),
        "normalized_vectors_total": sum(item["verified_vectors"] for item in checks),
        "examples": examples,
        "total_at_maximum_m": totals[-1],
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
