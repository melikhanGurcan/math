"""Exact joint stabilization via live suffixes and short prefix replacements."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE / 'growth.py'))
start, steps, pair, require = [G[key] for key in ('init', 'successors', 'output', 'require')]
CREDIT = (2, 1, 0, 1, 1)
BASIS = tuple(1 << (2*i + 2) for i in range(9))
TABLE = list(steps(BASIS))
END = (0, 1, 2, 3, 4, 6, 7, 8)


def digest(items):
    return hashlib.sha256(json.dumps(sorted(items), separators=(',', ':')).encode()).hexdigest()


def project(s, x):
    return tuple(x[i] if i in s else 0 for i in range(9))


def pre(d, s):
    mask = 0
    for x in s:
        mask |= TABLE[d][x]
    return tuple(i for i, e in enumerate(BASIS) if mask & (3*e))


def backwards():
    """The two constant absent classes are never counted in the live set."""
    require(tuple(i for i, e in enumerate(BASIS) if (pair(BASIS)[0] | pair(BASIS)[1]) & e)
            == END, 'acceptance')
    for row in TABLE:
        for j, dest in enumerate(row):
            for i, x in enumerate(BASIS):
                for p in (0, 1):
                    if (x << p) & dest:
                        require((i >= 4) == (j >= 4), 'projection mixing')
                        if i >= 4:
                            require(1 + CREDIT[j-4] <= CREDIT[i-4] + 3*p, 'edge potential')
    sets = {END}
    while True:
        more = {pre(d, s) for s in sets for d in range(7)}
        if more <= sets:
            return sorted(sets)
        sets |= more


def allowed(x, r):
    """An erased coordinate is zero. The largest count in a mask is bit_length - 1."""
    return all(3*(v.bit_length()-1) <= r+c for v, c in zip(x[4:], CREDIT))


def layer(a):
    return {y: w + str(d) for x, w in sorted(a.items()) for d, y in enumerate(steps(x))}


def finite(live):
    """Unbounded record masks. Each witness entry is a pair of whole input words."""
    G['validate']()
    free, absent = {start(False): ''}, {start(True): ''}
    witnesses = {}
    short = []
    for r in range(1, 9):
        older, free, absent = free, layer(free), layer(absent)
        if r in (3, 6):
            cap = 2 << (r//3)
            a, b = [{pair(x) for x in xs if pair(x)[1] < cap} for xs in (free, absent)]
            require(a == b, 'small bounds')
            short.append(len(a))
        if r == 7:
            matches = []
            splits = []
            for s in live:
                index = {project(s, x): w for x, w in sorted(free.items())}
                keys = set()
                for x, w in sorted(absent.items()):
                    restricted = project(s, x)
                    if allowed(restricted, 7):
                        require(restricted in index, 'seven-step replacement')
                        matches.append((s, w, index[restricted]))
                        keys.add(restricted)
                splits.append(dict(live=s, projected=len(keys)))
            witnesses['replacement'] = matches
        if r == 8:
            require(older.keys() <= free.keys(), 'persistence')
            witnesses['extension'] = [(w, free[x]) for x, w in sorted(older.items())]
    return dict(small_counts=short, seven_prefixes=len(older), eight_prefixes=len(free),
                extensions=len(witnesses['extension']), extension_digest=digest(witnesses['extension']),
                cases=splits, replacements=len(matches), replacement_digest=digest(matches)), witnesses


def scan(k, live):
    """All prefixes of length r, restricted by each possible suffix live set."""
    old = {s: {project(s, start(True))} for s in live}
    transitions = {s: [(t, d) for t in live for d in range(7) if pre(d,t) == s] for s in live}
    counts, sizes = [], []
    previous = json.loads((HERE / 'growth.json').read_bytes())['counts']
    for r in range(1, 3*k+1):
        new = {s: set() for s in live}
        # Replace the bit length test by independent exclusive upper bounds.
        a, b, c = (2 << ((r+j)//3) for j in (2,1,0))
        for s, xs in old.items():
            destinations = transitions[s]
            for x in xs:
                ys = tuple(steps(x))
                for t, d in destinations:
                    y = ys[d]
                    if len(t) != 9:
                        y = project(t, y)
                    if y[4] < a and y[5] < b and y[6] < c and y[7] < b and y[8] < b:
                        new[t].add(y)
        sizes.append(sum(map(len, new.values())))
        old = new
        if r % 3 == 0:
            j = r//3
            # An accepting coordinate has no remaining steps. Impose the exact cap.
            pairs = {pair(z) for z in old[END] if pair(z)[1] < 2 << j}
            require(all(not (p & 1) and (p & q) == q and p < (2 << r)
                        for p, q in pairs), 'count masks')
            if j <= len(previous):
                require(len(pairs) == previous[j-1]['persistent'], 'earlier table')
            require((2**(r+1)-2, 2**(j+1)-2) in pairs, 'sharp onset')
            counts.append(dict(k=j, persistent=len(pairs), total=len(pairs)+(3 if j==1 else 4),
                               first_stable_length=r, pairs_digest=digest(pairs)))
    return dict(records_by_depth=sizes, counts=counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witnesses', action='store_true')
    parser.add_argument('--bound', type=int, choices=range(1, 11), default=9)
    options = parser.parse_args()
    live = backwards()
    proof, witnesses = finite(live)
    if options.witnesses:
        print(json.dumps(witnesses, separators=(',', ':')))
    else:
        print(json.dumps(dict(**proof, **scan(options.bound, live)), indent=2))
