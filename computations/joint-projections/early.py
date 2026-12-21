"""Finite language certificate for the first failure of width.

Run with Python 3 from any directory. All tests use exact integer arithmetic.
The fitted automata are only candidates until the closure and output tests pass.
"""
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path
import runpy
import json

HERE = Path(__file__).resolve().parent
DATA = runpy.run_path(str(HERE / "shortening.py"))
ABSENT, FREE = DATA["ABSENT"], DATA["FREE"]
EDGES, FILTERS, PRED, CREDIT = (DATA[n] for n in ("EDGES", "FILTERS", "PRED", "CREDIT"))
output, project, edges = (DATA[n] for n in ("output", "live", "edges"))
BASE = 5


def check(ok, tag):
    if not ok:
        raise ValueError(tag)


def low(x, m):
    return x[0].bit_length() <= m + 1


def high(x, m):
    return x[0].bit_length() >= m + 1


def initial(x):
    return [{project(x, s)} for s in range(5)]


def bounded(rows, h):
    return [{x for x in t if high(output(x), h - 6)} for t in rows]


def compare(limit):
    """At time h, the long length is h-2 and the short length is h-3."""
    long = initial(ABSENT)
    a, b = initial(ABSENT), initial(FREE)
    for h in range(3, limit + 1):
        long = edges(long, h - 2, 2)[0]
        if h > 3:
            a = edges(a, h - 3, 3)[0]
            if h <= 13:
                b = edges(b, h - 3, 3)[0]
            if h == 13:
                check(a == b, "short transfer")
            if h > 13:
                a = b = bounded(a, h)
        long = [x - (y & z) for x, y, z in zip(long, a, b)]
        yield h, (a, long), b


@lru_cache(None)
def symbol(t):
    return t


def letters(x, n):
    """One symbol contains three P positions and one Q position per class."""
    check(all(not v & 1 for v in x), "count zero")
    def chunk(c):
        return symbol(tuple((v >> (1 + 3*c)) & 7 if i < 4 else (v >> (1 + c)) & 1
                     for i, v in enumerate(x)))
    check(all(v.bit_length() <= 1 + n*(3 if i < 4 else 1)
              for i, v in enumerate(x)), "overlong sample")
    return tuple(chunk(c) for c in range(n))


def fit(words, depth, look):
    """Infer a candidate DFA by merging trie nodes with matching continuations."""
    trie, heights, finals = [{}], [0], set()
    for word in words:
        state = 0
        for c in word:
            if c not in trie[state]:
                trie[state][c] = len(trie)
                trie.append({})
                heights.append(heights[state] + 1)
            state = trie[state][c]
        finals.add(state)
    sig = [int(i in finals) for i in range(len(trie))]
    for _ in range(look):
        db = {(False, ()):0}
        sig = [db.setdefault((i in finals, tuple(sorted((a, sig[j]) for a, j in t.items() if sig[j]))), len(db))
               for i, t in enumerate(trie)]
    keys = {}
    cls = [keys.setdefault((min(h, 5), g), len(keys))
           for h, g in zip(heights, sig)]
    trans, end = {}, set()
    for i, t in enumerate(trie):
        if heights[i] + look >= depth:
            continue
        src = cls[i]
        row = {c:cls[v] for c, v in t.items()}
        check(trans.setdefault(src, row) == row, ("increase look", i, len(trie), look, depth))
        if i in finals:
            end.add(src)
    check(all(j in trans for t in trans.values() for j in t.values()), ("increase depth", len(trans), sum(j not in trans for t in trans.values() for j in t.values())))
    return trans, end


def candidates(top=13, look=5):
    words = defaultdict(set)
    for h, (a, b), _ in compare(3*top + 2):
        if h < 3*BASE:
            continue
        n = h // 3 + 1
        for kind, rows in enumerate((a, b)):
            for s, t in enumerate(rows):
                words[kind, h % 3, s].update(letters(x, n) for x in t)
    result = {}
    for key, ws in sorted(words.items()):
        result[key] = fit(ws, top + 1, look)
    return result


ZERO = (0,)*9


def chunk_step(c, carry, d, s):
    y = list(carry)
    for i, j, b in EDGES[d]:
        if i >= 0 and j in FILTERS[s]:
            y[j] |= c[i] << b
    return (tuple(v & (7 if i < 4 else 1) for i, v in enumerate(y)),
            tuple(v >> (3 if i < 4 else 1) for i, v in enumerate(y)))


def images(machines, kind, phase, s):
    """Advance by one digit, determinizing projected output labels."""
    old = (phase - 1) % 3
    sources = [machines[kind, old, PRED[d][s]] for d in range(7)]
    start = frozenset((d, 0, tuple(int((-1, j, 1) in EDGES[d] and j in FILTERS[s])
                                  for j in range(9))) for d in range(7))
    def arcs(node):
        if not node:
            return
        d, u, b = node
        trans, final = sources[d]
        if u in final and not phase:
            yield b, ()
        for c, v in trans[u].items():
            a, t = chunk_step(c, b, d, s)
            yield a, (d, v, t)
    def is_end(node):
        if not node:
            return True
        d, u, b = node
        return phase and u in sources[d][1] and b == ZERO
    return dfa(start, arcs, is_end)


def dfa(start, arcs, is_end):
    """Subset construction, omitting the common rejecting sink."""
    memo = {}
    keys = {start:0}
    todo = deque([start])
    trans, final = {}, set()
    while todo:
        cur = todo.popleft()
        q = keys[cur]
        if any(map(is_end, cur)):
            final.add(q)
        dest = defaultdict(set)
        for u in cur:
            if u not in memo:
                memo[u] = list(arcs(u))
            for c, v in memo[u]:
                dest[c].add(v)
        row = {}
        for c, values in dest.items():
            nxt = frozenset(values)
            if nxt not in keys:
                keys[nxt] = len(keys)
                todo.append(nxt)
            row[c] = keys[nxt]
        trans[q] = row
    return trans, final


def step(t, q, c):
    return t.get(q, {}).get(c, -1)


def width(p, w):
    """Trailing zeros in P relative to the end of the current chunk, capped at ten."""
    return 3 - p.bit_length() if p else min(10, w + 3)


def closure(machines, key):
    """Check an exact language identity by exhausting a finite product."""
    kind, phase, s = key
    raw, end = images(machines, *key)
    t, f = machines[key]
    short, stops = machines[0, phase, s]
    start = (0, 0, 0, 10, False, 0)
    todo = [start]
    seen = {start}
    for p, q, b, w, ok, n in todo:
        fits = p in end and ok and (b not in stops if kind else w <= 9 - phase)
        if phase or n > BASE + 1:
            check(fits == (q in f), ("closure", key, p, q, w, n))
        for c in raw.get(p, {}).keys() | t.get(q, {}).keys():
            cap = all(not c[i] or phase + CREDIT[i] >= 3 for i in range(4, 9))
            nxt = (step(raw, p, c), step(t, q, c), step(short, b, c) if kind else 0,
                   width(c[0] | c[1] | c[2] | c[3], w), cap, min(n + 1, BASE + 2))
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return [len(t), len(raw), len(seen)]

def outputs(machine):
    t, f = machine
    def arcs(u):
        for c, v in t[u].items():
            yield (c[0] | c[1] | c[2] | c[3], c[4] | c[6] | c[7] | c[8]), v
    return dfa(frozenset([0]), arcs, lambda x:x in f)


# Target letters are pairs (three bits, one bit). The first P symbol
# records low holes. For width 3k-2 the penultimate P symbol is one.
def target(st, c):
    if st is None:
        return None
    n, first, tail, lowq, holes, adj, last, delay = st
    p, q = c
    if (not n and p not in (3, 4, 5, 6, 7)) or (n and p not in (0, 1, 3, 7)):
        return None
    if n >= 2 and tail[2] in (0, 1) and p:
        return None
    if n >= 4 and tail[0] != 7:
        return None
    if n:
        lowq = lowq | ((1 << (n - 1)) if n <= 3 and not delay else 0)
        holes = min(3, holes + 1 - delay)
        adj = adj or (not delay and not last)
        last = delay
    if holes > 2:
        return None
    return (min(BASE + 2, n + 1), first if n else p, tail[1:] + (p,), lowq, holes, adj, last, q)


TARGET = (0, 0, (0, 0, 0), 0, 0, False, 1, 1)


def catalog(st):
    if st is None:
        return False, False
    n, p, (w, x, y), lo, h, adj, last, delay = st
    if n < BASE + 1 or w not in (3, 7) or y or delay:
        return False, False
    if x:
        # One width above the short length.
        return (x == 1 and w == 7 and h <= 1 and last and p == (6 if lo == 1 else 7)), False
    if h == 0:
        return p == 7, False
    if h == 1:
        if lo == 1:
            return p == 6, False
        if lo == 2 and p == 5:
            return True, w == 7
        return p == 7, False
    if w != 3 or not last:
        return False, False
    a = 4 if lo == 3 else 3 if lo == 6 else 6 if lo & 1 else 7
    return p == a, adj and p == a


def final_language(machines, expected=catalog):
    """Test the three upper widths and the difference at every eligible width."""
    a, f = outputs(machines[0, 0, 2])
    b, g = outputs(machines[1, 0, 2])
    alphabet = {(p, q) for p in range(8) for q in range(2)}
    check(all(c in alphabet for t in (a, b) for row in t.values() for c in row), "symbol")
    start = (0, 0, TARGET, 10)
    seen, todo = {start}, [start]
    for i, j, st, w in todo:
        cat, missing = expected(st)
        actual = (i in f or j in g) and w <= 7
        diff = j in g and i not in f and 6 <= w
        check(actual == cat and diff == missing, ("output", i, j, st, w, cat, missing, actual, diff))
        for c in alphabet:
            nxt = (step(a, i, c), step(b, j, c), target(st, c), width(c[0], w))
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return [len(a), len(b), len(seen)]


def base_test(machines, rows):
    """Compare all accepted words of length at most six to the exact base."""
    sizes = []
    for kind, row in enumerate(rows):
        for s, targets in enumerate(row):
            t, f = machines[kind, 0, s]
            actual = set()
            todo = [(0, ())]
            while todo:
                u, w = todo.pop()
                if u in f:
                    actual.add(w)
                if len(w) < BASE + 1:
                    todo.extend((v, w + (c,)) for c, v in t[u].items())
            check(actual == {letters(x, BASE + 1) for x in targets}, ("base", kind, s))
            sizes.append(len(actual))
    return sizes


def explicit(k):
    """An independent description as pairs of integer masks."""
    m = 3*k - 3
    q = (2 << k) - 2
    d = (1 << m) - 2
    f = (2 << m) - 2
    pairs = set()
    for p in (d, f):
        pairs.update([(p, q), (p - 2, q - 2), (p - 4, q - 4)])
        pairs.update((p, q - (1 << i)) for i in range(2, k + 1))
    for i in range(1, k - 1):
        for j in range(i + 1, k):
            cut = {(1, 2):6, (2, 3):8}.get((i, j), 2 if i == 1 else 0)
            pairs.add((d - cut, q - (1 << i) - (1 << j)))
    extra = (2 << (m + 1)) - 2
    pairs.update([(extra, q), (extra - 2, q - 2)])
    pairs.update((extra, q - (1 << i)) for i in range(2, k))
    missing = {(d - 6, q - 6), (d - 8, q - 12), (f - 4, q - 4)}
    missing.update((d, q - (3 << i)) for i in range(3, k - 1))
    check(len(pairs) == k*(k + 1) // 2 + 5 + k and len(missing) == k - 1, "cardinality")
    return pairs, missing


def finite():
    """Full scans through k=5, without dropping low-width rows."""
    result = []
    long = a = initial(ABSENT)
    b = initial(FREE)
    for h in range(3, 16):
        long = edges(long, h - 2, 2)[0]
        if h > 3:
            a = edges(a, h - 3, 3)[0]
            b = edges(b, h - 3, 3)[0]
        if h not in (9, 12, 15):
            continue
        k = h // 3
        eligible = {output(x) for x in long[2] if low(output(x), h - 3)}
        u, v = set(map(output, a[2])), set(map(output, b[2]))
        check(u | v <= eligible, "persistence")
        ea, eb = eligible - u, eligible - v
        if k == 3:
            check(ea == {(122, 10), (56, 8)} and
                  eb == ea | {(8, 8), (10, 10), (24, 8), (26, 10), (58, 10)}, "cap three")
        else:
            pairs, missing = explicit(k)
            check(ea == eb == missing, ("missing", k))
            check(pairs == {output(x) for x in long[2] if high(output(x), h - 4)},
                  ("catalogue", k))
        result.append([k, len(eligible), len(u), len(v), sorted(ea), sorted(eb)])
    return result


def replay():
    """Use the original 35 states, bypassing the nine classes and filters."""
    raw = DATA["RAW"]
    direct = DATA["TERMINAL"]["reference"]["direct"]
    total = visible = 0
    for k in range(4, 25):
        examples = ["531" + "631"*(k - 3) + "6630"]
        examples.extend("531" + "631"*(k - 3 - j) + "6600" + "631"*j for j in range(k - 2))
        for fixed in (False, True):
            values = set()
            for text in examples:
                digits = tuple(map(int, text))
                check(len(digits) == 3*k - 2, "length")
                x = raw["initial"](fixed)
                for d in digits:
                    x = raw["update"](x, d)
                pair = raw["pair"](x)
                values.add(pair)
                total += 1
                if k == 4:
                    check(direct(digits, fixed)[0] == pair, "visible supports")
                    visible += 1
            check(values == explicit(k)[1], "two-run outputs")
    return [total, visible]


def controls(machines, rows):
    """Reject altered data in three different parts of the proof."""
    failures = []
    def reject(label, test):
        try:
            test()
        except ValueError as e:
            check(e.args[0][0] == label, ("unexpected rejection", e))
            failures.append(label)
        else:
            raise ValueError(("missed alteration", label))
    def flip(key, s):
        t, f = machines[key]
        return {**machines, key:(t, f ^ {s})}
    # Choose the final state of an actual base word.
    s = 0
    for c in letters(next(iter(rows[0][2])), BASE + 1):
        s = machines[0, 0, 2][0][s][c]
    reject("base", lambda:base_test(flip((0, 0, 2), s), rows))
    key = (1, 1, 2)
    reject("closure", lambda:closure(flip(key, 0), key))
    def wrong(st):
        if st is not None and st[3] == 5:  # wrongly forbid holes 1 and 3
            return False, False
        return catalog(st)
    reject("output", lambda:final_language(machines, wrong))
    return failures


def main():
    machines = candidates()
    rows = list(compare(3*BASE))[ - 1][1]
    base = base_test(machines, rows)
    tables = [[*key, *closure(machines, key)] for key in sorted(machines)]
    result = dict(base_short_residual_sizes=base,
                  kind_phase_filter_candidate_image_product=tables,
                  state_totals=[sum(r[i] for r in tables) for i in (3, 4, 5)],
                  projected_short_residual_product=final_language(machines),
                  cap_eligible_absent_free_missing_absent_missing_free=finite(),
                  word_starts_visible=replay(), altered_cases_rejected=controls(machines, rows))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
