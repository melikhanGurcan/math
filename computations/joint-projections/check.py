"""Joint projections by hidden paths with a strict-subset flag."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import runpy

geometry = runpy.run_path(str(Path(__file__).resolve().parent.parent /
                              "support-languages" / "check.py"))
step, label = geometry["geometric"], geometry["LABEL"]


def require(ok):
    if not ok:
        raise ArithmeticError("Inconsistent support projections")


def inside(x, y):
    return label[x] & ~label[y] == 0


@cache
def edges(state, a):
    # A competitor matching the visible prefix has a false strictness bit.
    # A proper subset stays proper during every compatible continuation.
    i, rivals = state
    out = []
    for bit in (0, 1):
        for j in step(i, bit, a):
            smaller = {(l, strict or b < bit or label[l] != label[j])
                       for k, strict in rivals for b in range(bit+1)
                       for l in step(k, b, a) if inside(l, j)}
            out.append((code((j, tuple(sorted(smaller)))), bit))
    return out


states = []
index = {}


def code(key):
    if key not in index:
        index[key] = len(states)
        states.append(key)
    return index[key]


def initial(fixed):
    return tuple((code((i, tuple((k, label[i] != label[k]) for k in range(6)
                                  if inside(k, i)))), 1)
                 for i in range(1 if fixed else 6))


@cache
def row(i, a):
    return edges(states[i], a)


def update(record, a):
    dest = {}
    for i, counts in record:
        for j, bit in row(i, a):
            dest[j] = dest.get(j, 0) | (counts << bit)
    return tuple(sorted(dest.items()))


def pair(record):
    p = q = 0
    for i, counts in record:
        j, rivals = states[i]
        if j:
            p |= counts
            if not any(k and strict for k, strict in rivals):
                q |= counts
    return p, q


def evaluate(word):
    record = initial(False)
    for a in word:
        record = update(record, int(a))
    return pair(record)


def direct(word):
    # Independent subset test by materializing every visible support.
    histories = {(i, label[i]) for i in range(6)}
    for a in word:
        histories = {(j, (s << 3) | bit << 2 | label[j])
                     for i, s in histories for bit in (0, 1) for j in step(i, bit, a)}
    supports = {s for i, s in histories if i}
    paid = sum(4 << (3*i) for i in range(len(word)))
    p = q = 0
    for s in supports:
        size = 1 << (paid & s).bit_count()
        p |= size
        if not any(t != s and t & s == t for t in supports):
            q |= size
    return p, q


def digits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def collect(fixed, length):
    layer = {initial(fixed): ""}
    sizes = []
    results = {}
    for m in range(1, length+1):
        nxt = {}
        for record, word in layer.items():
            for a in range(7):
                nxt.setdefault(update(record, a), word+str(a))
        layer = nxt
        found = {}
        for record, word in layer.items():
            p, q = pair(record)
            if q < 16:
                require(p < 1024 and p & q == q)
                found.setdefault((p, q), word)
        sizes.append([m, len(layer), len(found)])
        if not fixed or m == length:
            for key, word in found.items():
                results.setdefault(key, word)
    return sizes, results


def main():
    direct_checks = 0
    for n in range(1, 5):
        for word in product(range(7), repeat=n):
            require(evaluate(word) == direct(word))
            direct_checks += 1
    for k in range(1, 41):
        require(evaluate('531'+'631'*(k-1)) == (2**(3*k+1)-2, 2**(k+1)-2))
    steps, shortest = collect(False, 11)
    suffix, stable = collect(True, 9)
    rows = []
    for p, q in sorted(set(shortest) | set(stable)):
        word = '020'+stable[p, q] if (p, q) in stable else None
        first = shortest.get((p, q), word)
        require(evaluate(first) == (p, q))
        if word:
            require(evaluate(word) == (p, q))
        require(bool(word) == (not bool(p & 1)))
        rows.append(dict(all=digits(p), minimal=digits(q), shortest=first, length12=word))
    require(len(rows) == 40 and len(stable) == 36)
    print(json.dumps(dict(direct_checks=direct_checks, sharp_examples=40,
                          free_layers=steps, absent_layers=suffix, pairs=rows), indent=2))


if __name__ == "__main__":
    main()
