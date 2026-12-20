"""Right-to-left visible-support calculation for the pentagon chain.

Standard library only. Run with --full for the 27-digit sweep, optionally
--pairs for the sorted mask pairs. No input from the forward enumerations.
"""
import argparse
import hashlib
import json
from functools import cache
from itertools import product


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


# Ratio cells scaled by four. Endpoints of nondegenerate cells are excluded.
CELL = (None, (0, 0), (0, 2), (2, 2), (2, 4), (4, 4))
OBS = (0, 1, 3, 3, 3, 2)
DIGITS = range(7)
START = (1, 1, 1, 0, 0, 0, 0)*2
FINAL = (3, 10)


def overlap(u, v):
    a, b = u
    c, d = v
    if a == b:
        return a == c == d or c < a < d
    if c == d:
        return a < c < b
    return max(a, c) < min(b, d)


@cache
def successors(i, pay, d):
    # The paid endpoint is 2(1-t) at t = -2,-1,-1/2,0,1/2,1,2.
    t = (6, 4, 3, 2, 1, 0, -2)[d]
    if not i:
        if not pay:
            return (0,)
        image = (t, t)
    else:
        a, b = CELL[i]
        image = a+2, b+2
        if pay:
            image = min(t, a+2), max(t, b+2)
    return tuple(j for j in range(1, 6) if overlap(image, CELL[j]))


def machine(strict):
    # Suffix boundary states for exactly equal and strictly smaller supports.
    states = []
    for a in (1, 2, 3):
        equal = tuple(i for i in range(1, 6) if OBS[i] == a)
        less = tuple(i for i in range(1, 6) if OBS[i] != a and not OBS[i] & ~a)
        states.append((equal, less if strict else ()))
    graph = []
    for equal, less in states:
        row = []
        for d in DIGITS:
            arcs = []
            for pay, a in product(range(2), range(4)):
                first, second = set(), set()
                for i in range(6):
                    if OBS[i] & ~a:
                        continue
                    for b in range(pay+1):
                        same = (b, OBS[i]) == (pay, a)
                        for j in successors(i, b, d):
                            if j in equal and same:
                                first.add(i)
                            if j in less or (j in equal and not same):
                                second.add(i)
                if first:
                    q = tuple(sorted(first)), tuple(sorted(second)) if strict else ()
                    if q not in states:
                        states.append(q)
                    arcs.append((states.index(q), pay))
            row.append(arcs)
        graph.append(row)

    # Only an absent left endpoint can start the candidate or a rival.
    final = {j for j, (same, less) in enumerate(states) if 0 in same and 0 not in less}
    live = set(final)
    while True:
        more = {i for i, row in enumerate(graph) if any(
            j in live for block in row for j, _ in block)}
        if more <= live:
            break
        live |= more
    order = sorted(live)
    check(order[:3] == [0, 1, 2] and len(order) == 7 and final == {order[3]}, 'trim')
    return len(graph), [[[(order.index(j), b) for j, b in block if j in live]
                         for block in graph[i]] for i in order]


def steps(x):
    # The graph construction below checks these union-and-shift formulas.
    a,b,c,p,e,f,g,h,i,j,q,l,m,n = x
    u = c | e | ((c | g) << 1)
    v = (c | g) << 1
    w = c | e | ((c | f) << 1)
    z = (c | e | f | g) << 1
    r = j | l
    s = j | n
    y = (i | l) << 1
    yield (u | b<<1, 0, 0, p, b, c | g | v | b<<1, 0,
           r | i<<1, 0, 0, q, i, s | i<<1, 0)
    yield (u, 0, 0, p | b<<1, b | b<<1, c | g | v, 0,
           r, 0, 0, q | i<<1, i, s, 0)
    yield (u, v | b<<1, v, p | v, b, c | g, b<<1,
           r, i<<1, 0, q | s<<1, i, s, i<<1)
    yield (c | e | (c | e)<<1, v | b<<1, v, p | (c | e)<<1, b, c | g, b<<1,
           r, i<<1, 0, q | r<<1, i, s, i<<1)
    yield (w, z | b<<1, z, p | (c | f)<<1, b, c | g, b<<1,
           r, y, l<<1, q | (j | m)<<1, i, s, i<<1)
    yield (w, z | b<<1, z, p | a<<1, b, c | g, b<<1,
           r, y, l<<1, q | h<<1, i, s, i<<1)
    yield (w | a<<1, z | (a | b)<<1, z | a<<1, p, b, c | g, b<<1,
           r | h<<1, y | h<<1, (l | h)<<1, q, i, s, i<<1)


def contexts(graphs):
    # A different even bit for each coordinate separates unpaid/paid edges.
    basis = tuple(1 << (2*i) for i in range(14))
    incoming = []
    for d, digit in enumerate(steps(basis)):
        expected = [0]*14
        for base, graph in zip((0, 7), graphs):
            for i, row in enumerate(graph):
                for j, b in row[d]:
                    expected[base+j] |= basis[base+i] << b
                    if j == 3:
                        check(b == int(i != 3), 'price of entry')
            check((3, 0) in graph[3][d], 'absence loop')
        check(tuple(expected) == digit, ('digit', d))
        incoming.append([sum(1 << i for i, v in enumerate(basis) if 3*v & e)
                         for e in expected])

    cases = {sum(1 << j for j in FINAL)}
    while True:
        more = set()
        for row, s in product(incoming, cases):
            mask = 0
            for j, sources in enumerate(row):
                if (s >> j) & 1:
                    mask |= sources
            more.add(mask)
        if more <= cases:
            return cases
        cases |= more


def normalizers(cases, k):
    # A minimal nonterminal coordinate containing k or more must overflow
    # if consulted. Preserve this obstruction by marking it with exactly k.
    result = []
    for bad in range(128):
        keep = 0
        for c in cases:
            if not (c & (bad << 7)):
                keep |= c
        result.append(tuple(i for i in range(14) if not (keep >> i) & 1))
    return result


def direct(word):
    # Materialize visible supports from left to right on short inputs.
    paths = {(0, 0)}
    for d in word:
        paths = {(j, (mask << 3) | (b << 2) | OBS[j])
                 for i, mask in paths for b in range(2) for j in successors(i, b, d)}
    visible = {mask for j, mask in paths if j}
    paid = sum(4 << (3*i) for i in range(len(word)))
    p = q = 0
    for mask in visible:
        tag = 1 << (mask & paid).bit_count()
        p |= tag
        if all(other == mask or other & ~mask for other in visible):
            q |= tag
    return p, q


def run(k):
    check(type(k) is int and k >= 0, "nonnegative integer cap")
    sizes, graphs = zip(machine(False), machine(True))
    cases = contexts(graphs)
    hide = normalizers(cases, k)
    checked = 0
    for size in range(5):
        for word in product(DIGITS, repeat=size):
            x = START
            for d in reversed(word):
                x = tuple(steps(x))[d]
            check((x[3], x[10]) == direct(word), word)
            checked += 1
    marker = 1 << k
    cap = marker << 1
    layers = []
    states = {START}
    for _ in range(3*max(1,k)):
        nxt = set()
        for x in states:
            for y in steps(x):
                if y[10] >= cap:
                    continue
                b = ((y[7] >= marker) | ((y[8] >= marker) << 1) |
                     ((y[9] >= marker) << 2) | ((y[11] >= marker) << 4) |
                     ((y[12] >= marker) << 5) | ((y[13] >= marker) << 6))
                if b:
                    tmp = list(y)
                    for j in hide[b]:
                        tmp[j] = 0 if j < 7 else marker
                    y = tuple(tmp)
                nxt.add(y)
        states = nxt
        freq = {(x[3], x[10]) for x in states}
        layers.append([len(states), len(freq)])
    pairs = sorted(freq)
    check(all(q <= p and not (p & 1) and (q | p) == p for p, q in pairs), 'containment')
    # Among the four interval pairs at length two keep Q maxima at most k.
    extra = sum(t <= k for t in (0, 1, 1, 2))
    summary = dict(cap=k, raw_states=sizes, live_states=list(map(len, graphs)),
                   contexts=len(cases), direct_checks=checked, layers=layers,
                   persistent=len(pairs), total=len(pairs)+extra,
                   pairs_digest=hashlib.sha256(json.dumps(
                       pairs, separators=(',', ':')).encode()).hexdigest())
    return summary, pairs


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--full', action='store_true')
    cli.add_argument('--pairs', action='store_true')
    args = cli.parse_args()
    result, pairs = run(9 if args.full else 3)
    print(json.dumps(pairs, separators=(',', ':')) if args.pairs else json.dumps(result, indent=2))
