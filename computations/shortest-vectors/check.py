"""Exact support search versus word lifting on chains of pentagons."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import json


def require(condition, label):
    if not condition:
        raise ValueError(label)


def matrix(m):
    """Rows of the transpose, in A, B, E coordinate order."""
    rows = []
    for j in range(m):
        a, b, c, d, e = j, m + 1 + j, j + 1, m + 2 + j, 2 * m + 2 + j
        for coefficients in ((1, 1, -1, -1, 1), (0, 2, 1, -1, -2)):
            row = [0] * (3 * m + 2)
            for i, v in zip((a, b, c, d, e), coefficients, strict=True):
                row[i] = v
            rows.append(tuple(row))
    return tuple(rows)


def support(u):
    return sum(1 << i for i, x in enumerate(u) if x > 0)


def validate(m, rows, u):
    n = 3 * m + 2
    require(len(rows) == 2 * m and all(len(r) == n for r in rows), "block dimensions")
    require(len(u) == n and all(type(x) is Q and x >= 0 for x in u), "weights")
    require(sum(u) == 1, "normalization")
    for row in rows:
        require(sum(c * x for c, x in zip(row, u, strict=True) if c) == 0,
                "cancellation")


def solve(rows, columns):
    """Classify the kernel restricted to the selected columns.

    Forward elimination uses integer row operations. For nullity one, set
    the free variable to one and back-substitute with exact fractions.
    """
    k = len(columns)
    a = [[row[i] for i in columns] for row in rows]
    pivots = []
    for j in range(k):
        r = len(pivots)
        i = next((t for t in range(r, len(a)) if a[t][j]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        pivot = a[r]
        for t in range(r + 1, len(a)):
            row = a[t]
            if row[j]:
                p, q = pivot[j], row[j]
                for s in range(j, k):
                    row[s] = p * row[s] - q * pivot[s]
        pivots.append(j)

    if len(pivots) == k:
        return "trivial_kernel", None
    if len(pivots) < k - 1:
        return "multiple_dimensions", None
    x = [Q(0)] * k
    x[next(i for i in range(k) if i not in pivots)] = Q(1)
    for t in range(len(pivots) - 1, -1, -1):
        j, row = pivots[t], a[t]
        x[j] = -sum((row[s] * x[s] for s in range(j + 1, k)), Q(0)) / row[j]
    require(all(sum(c * z for c, z in zip(r, x, strict=True)) == 0
                for r in ([row[i] for i in columns] for row in rows)), "kernel")
    if min(x) <= 0:
        return "mixed_sign_or_zero", None
    total = sum(x)
    u = [Q(0)] * len(rows[0])
    for j, v in zip(columns, x, strict=True):
        u[j] = v / total
    return "positive", tuple(u)


def masks(n, k):
    """All n-bit masks with k positive coordinates, in increasing order."""
    s = (1 << k) - 1
    bound = 1 << n
    while s < bound:
        yield s
        low = s & -s
        large = s + low
        s = large | (((large ^ s) >> 2) // low)


def search(m, rows):
    """Derive the shortest vectors without a word table or support bound."""
    n = len(rows[0])
    tests = [(sum(1 << i for i, x in enumerate(row) if x > 0),
              sum(1 << i for i, x in enumerate(row) if x < 0)) for row in rows]
    stats = dict(tested=0, sign_excluded=0, trivial_kernel=0,
                 multiple_dimensions=0, mixed_sign_or_zero=0, positive=0)
    answers = {}
    for k in range(1, n + 1):
        last = count = 0
        for s in masks(n, k):
            require(s > last and s.bit_count() == k, "mask sequence")
            last, count = s, count + 1
            stats["tested"] += 1
            for p, q in tests:
                if bool(p & s) != bool(q & s):
                    stats["sign_excluded"] += 1
                    break
            else:
                cols = [i for i in range(n) if (s >> i) & 1]
                kind, u = solve(rows, cols)
                stats[kind] += 1
                if u is not None:
                    validate(m, rows, u)
                    require(support(u) == s and s not in answers, "solution support")
                    answers[s] = u
        require(count == comb(n, k), "mask count")
        if answers:
            require(stats["tested"] == sum(stats.values()) - stats["tested"],
                    "rank partition")
            return k, answers, stats
    raise ValueError("no positive kernel vector")


def lift(word):
    """Solve for the next pair's scale and the extra coordinate at each step."""
    require(word and set(word) <= set("ABC") and "AB" not in word, "illegal word")
    a, b = [Q(word[0] != "B")], [Q(word[0] != "A")]
    e = []
    for letter in word[1:]:
        c, d = int(letter != "B"), int(letter != "A")
        t = (2 * a[-1] + 4 * b[-1]) / (c + 3 * d)
        e.append(t * (c + d) - a[-1] - b[-1])
        a.append(t * c)
        b.append(t * d)
    u = a + b + e
    total = sum(u)
    return tuple(x / total for x in u)


def decode(m, u):
    word = []
    for i in range(m + 1):
        a, b = u[i], u[m + 1 + i]
        require(a + b > 0, "empty pair")
        word.append("B" if not a else "A" if not b else "C")
    return "".join(word)


def word_cost(word):
    return len(word) + word.count("C") + sum(
        word[j:j + 2] not in ("AC", "CB") for j in range(len(word) - 1))


def words(m, rows):
    generated = {}
    for letters in product("ABC", repeat=m+1):
        w = "".join(letters)
        if "AB" in w:
            continue
        u = lift(w)
        validate(m, rows, u)
        s = support(u)
        require(s.bit_count() == word_cost(w), "word cost")
        require(s not in generated and decode(m, u) == w, "distinct word")
        generated[s] = u
    return generated


def compare(m):
    rows = matrix(m)
    k, solutions, stats = search(m, rows)
    generated = words(m, rows)
    low = min(s.bit_count() for s in generated)
    require(low == k, "minimum support")
    require({s: u for s, u in generated.items() if s.bit_count() == low} == solutions,
            "vector correspondence")
    for u in solutions.values():
        require(lift(decode(m, u)) == u, "inverse on shortest vectors")
    q, r = divmod(m, 3)
    require(k == (5*m + 4)//3 and len(solutions) ==
            (2*q+2, (q+1)*(2*q+5), 1)[r], "closed forms")
    return dict(blocks=m, legal_words=len(generated), minimum=k,
                shortest_words=sorted(decode(m, u) for u in solutions.values()),
                support_search=stats)


def longer_example():
    u = tuple(Q(x, 8) for x in (3, 1, 1, 3, 0))
    rows = matrix(1)
    validate(1, rows, u)
    require(support(u) not in words(1, rows), "omitted nonminimum support")
    require(support(u).bit_count() > support(lift("AA")).bit_count(), "nonminimum")
    return dict(blocks=1, normalized=list(map(str, u)), decoded=decode(1, u),
                lifted=list(map(str, lift(decode(1, u)))))


def controls():
    rows, u = matrix(3), lift("ACBA")
    validate(3, rows, u)
    swapped = [list(row) for row in rows]
    for row in swapped[4:]:
        row[2], row[6] = row[6], row[2]
    changed = list(u)
    changed[0], changed[1] = changed[1], changed[0]
    trials = [
        ("shared pair reversed in last block", "cancellation",
         lambda: validate(3, swapped, u)),
        ("normalization doubled", "normalization",
         lambda: validate(3, rows, tuple(2*x for x in u))),
        ("middle block missing", "block dimensions",
         lambda: validate(3, rows[:2]+rows[4:], u)),
        ("permuted weights", "cancellation", lambda: validate(3, rows, changed)),
        ("forbidden transition", "illegal word", lambda: lift("AB")),
    ]
    rejected = []
    for name, reason, test in trials:
        try:
            test()
        except ValueError as exc:
            require(str(exc) == reason, "unexpected rejection")
            rejected.append(name)
        else:
            raise ValueError("accepted " + name)
    return rejected


if __name__ == "__main__":
    result = dict(chains=[compare(m) for m in range(1, 7)],
                  nonminimum=longer_example(), rejected=controls())
    print(json.dumps(result, indent=2, sort_keys=True))
