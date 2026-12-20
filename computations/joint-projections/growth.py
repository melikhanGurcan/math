"""Simultaneous projections by a checked quotient and bounded count masks."""
from pathlib import Path
import json
import runpy
import hashlib

HERE = Path(__file__).resolve().parent
ref = runpy.run_path(str(HERE / "check.py"))
K = 8


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def quotient(output, graph):
    """Remove states with no accepting future, then refine by labelled successors."""
    live = set(i for i, bit in enumerate(output) if bit)
    while True:
        pred = {i for i, row in enumerate(graph)
                if any(j in live for entry in row for j, _ in entry)}
        if pred <= live:
            break
        live |= pred
    c = [bit if i in live else -1 for i, bit in enumerate(output)]
    while True:
        types = {}
        new = []
        for i, row in enumerate(graph):
            columns = tuple(frozenset((c[j], paid) for j, paid in block if c[j] >= 0)
                            for block in row)
            new.append(types.setdefault((c[i], columns), len(types)) if i in live else -1)
        if new == c:
            return c
        c = new


def successors(record):
    """Seven digits in order. The two absent-state masks are always one."""
    a, b, c, d, h, i, j, l, m = record
    bc = b | c
    u = (bc | d) << 1
    x = u | (a << 1)
    r = i | l | m
    s = r | (j << 1)
    t = (j | l | m) << 1
    w = x | bc | 2
    z = ((a | bc) << 1) | bc
    e = u | a
    f = u | bc
    g = bc | (b << 1) | (a << 1)
    # Separate thresholds are applied by collapse below.
    yield (0, 0, a, g, 0, 0, r | ((h | m) << 1), h, 0)
    yield (0, 0, a, z | 2, 0, 0, r | 2, h, 0)
    yield (0, 0, a, w, 0, 0, s | 2, h, 0)
    yield (0, 0, 2 | a | (a << 1), f, 0, 0, s, h | 2, 0)
    yield (0, x | 2, e, f, 0, t, s, h, 2)
    yield (2, x, e, f, 2, t, s, h, 0)
    yield (x, x, e, f, t | (h << 1), t, s, h, 0)


def collapse(record, k):
    p = 2 << (3*k)
    q = 2 << k
    a, b, c, d, h, i, j, l, m = record
    return (a if a < p else p, b if b < p else p,
            c if c < p else p, d if d < p else p,
            h if h < q else q, i if i < q else q, j if j < q else q,
            l if l < q else q, m if m < q else q)


def output(record):
    a, b, c, d, h, i, j, l, m = record
    return a | b | c | d, h | j | l | m


def init(fixed):
    return (0,)*9 if fixed else (1,1,1,1,1,1,1,0,0)


def validate():
    first = [ref['initial'](flag) for flag in (False, True)]
    graph = []
    # Every call of row may append new states to the list.
    for i, _ in enumerate(ref['states']):
        graph.append([ref['row'](i, a) for a in range(7)])
    accept = [ref['pair']([(i, 1)]) for i in range(len(graph))]
    groups = [quotient(col, graph) for col in zip(*accept)]
    require(len(graph) == 35 and [max(c)+1 for c in groups] == [5,6], "class counts")

    def pack(rows):
        full = [[0]*5, [0]*6]
        for i, mask in rows:
            for c, x in zip(groups, full):
                if c[i] >= 0:
                    x[c[i]] |= mask
        require(full[0][0] == full[1][0] == 1, "absent state")
        return tuple(full[0][1:] + full[1][1:])

    for fixed in (False, True):
        require(pack(first[fixed]) == init(fixed), "base")
    # Use a different even bit position per class and check all contributions.
    test = tuple(1 << (2*(u+1)) for u in range(9))
    hits = [[1,*test[:4]], [1,*test[4:]]]
    expected = [[[0]*5,[0]*6] for _ in range(7)]
    outcomes = [0,0]
    for i, row in enumerate(graph):
        for z, c in enumerate(groups):
            if c[i] < 0:
                continue
            mask = hits[z][c[i]]
            if accept[i][z]:
                outcomes[z] |= mask
            for digit, edges in enumerate(row):
                for j, paid in edges:
                    if c[j] >= 0:
                        expected[digit][z][c[j]] |= mask << paid
    require(tuple(outcomes)==output(test), "acceptance")
    for nxt, (left, right) in zip(successors(test),expected,strict=True):
        require(left[0]==right[0]==1 and nxt==tuple(left[1:]+right[1:]), "transition")
    # This argument uses full count masks, with no upper bound on either set.
    raw = {first[0]}
    current = {init(False)}
    sizes = []
    exceptions = {(1, 1), (3, 3), (7, 3), (7, 7)}
    for m in range(1, 9):
        raw = {ref['update'](x, d) for x in raw for d in range(7)}
        nxt = {y for x in current for y in successors(x)}
        require(nxt == {pack(r) for r in raw}, "full records")
        require({output(x) for x in nxt} == {ref['pair'](r) for r in raw}, "full pairs")
        if m >= 2:
            lost = {output(x) for x in current} - {output(x) for x in nxt}
            require(lost == (exceptions if m == 3 else set()), "short lengths")
        if m == 8:
            require(current <= nxt, "length seven embeds in length eight")
        sizes.append(len(nxt))
        current = nxt
    return len(graph), sizes


def bfs(k, fixed):
    record = init(fixed)
    layer = {record:''}
    seen = set()
    found = {}
    depth = 3*k if fixed else 3*k+2
    # Each accepted pair at an absent start extends to depth by leading zeros.
    # The unrestricted zero-length word must never stand for a positive input.
    for size in range(depth+1):
        fresh = {}
        if size or fixed:
            for record, word in layer.items():
                p, q = output(record)
                if q < (2 << k):
                    require(p < (2 << (3*k)) and p & q == q, "width")
                    found.setdefault((p,q), word)
        if size == depth:
            break
        if size or fixed:
            seen.update(layer)
        for record, word in layer.items():
            for d, x in enumerate(successors(record)):
                val = collapse(x,k)
                if val not in seen and val not in fresh:
                    fresh[val] = word + str(d)
        layer = fresh
    return found, len(seen)+len(layer)


def layers():
    # Tests against the unrestricted rival-set computation use unbounded masks.
    n, sizes = validate()
    free, first_count = bfs(K, False)
    absent, second_count = bfs(K, True)
    require(set(absent) == {p for p in free if not (p[0] & 1)}, "exceptional pairs")
    history = {}
    checked = 0
    for key, first in sorted(free.items()):
        p,q = key
        require(q & p == q and len(first) >= 1 and ref['evaluate'](first) == key, "first witness")
        checked += 1
        extra = []
        if key in absent:
            word = absent[key]
            require(len(first) <= len(word) + 3, "prefix order")
            require(ref['evaluate']("020"+word) == key, "long witness")
            checked += 1
            for length in range(len(first)+1, len(word)+3):
                witness = next((w.zfill(length) for w in (first,word) if len(w) <= length
                                and ref['evaluate'](w.zfill(length)) == key), None)
                require(witness is not None, ("gap", key, length, first, word))
                checked += 1
                extra.append(witness)
        history[key] = (first,extra,absent.get(key))
    original = json.loads((HERE / 'expected.json').read_bytes())
    def mask(nums):
        return sum(1 << x for x in nums)
    ref3 = {(mask(r["all"]),mask(r["minimal"])):len(r["shortest"]) for r in original['pairs']}
    require(ref3=={key:len(w) for key,w in free.items() if key[1]<16}, "old table")
    data = []
    for k in range(1,K+1):
        keys = [key for key in free if key[1] < 2 << k]
        permanent = [key for key in keys if key in absent]
        longest = max(len(free[p]) for p in permanent)
        require(longest == 3*k and all(len(absent[p]) <= 3*k for p in permanent), "stability")
        require(all(len(free[p]) <= longest for p in keys), "first occurrence")
        data.append(dict(k=k, total=len(keys), persistent=len(permanent),
                         first_stable_length=longest,
                         first_occurrences=[sum(len(free[p]) == m for p in keys)
                                            for m in range(1,longest+1)]))
    witnesses = [[p,q,*entry] for (p,q),entry in history.items()]
    digest = hashlib.sha256(json.dumps(witnesses,separators=(",",":")).encode()).hexdigest()
    result = dict(raw_states=n, all_classes=5, minimal_classes=6,
                  full_records_by_length=sizes,
                  unrestricted_records=first_count, absent_records=second_count,
                  checked_words=checked, witness_digest=digest, counts=data)
    return result,witnesses


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    result, witnesses = layers()
    if args.witnesses:
        print(json.dumps(witnesses, separators=(",", ":")))
    else:
        print(json.dumps(result, indent=2))
