"""Check the fixed matching sweep, its sharp trial count and the local proofs."""
import json
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from frontier import advance
from potential import Partitions
from reader import Reader
from solver import Instance, Profiles


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def size(h):
    return -1 if h is None else h.bit_count()


def small(n, extended):
    pairs = list(combinations(range(n), 2))
    masks = range(1 << len(pairs))
    subsets = [[s for s in masks if s & ~r == 0] for r in masks]
    incident = [len({v for i, pair in enumerate(pairs) if r >> i & 1 for v in pair})
                for r in masks]
    matching = [max(size(s) for s in subsets[r] if incident[s] == 2*size(s)) for r in masks]
    counts = {}
    for t in range(2, n+1):
        for d in range(3):
            counts[t, d] = [frozenset(size(p)+r for p in subsets[g] for r in range(d+1)
                                      if incident[p]+r >= t+d) for g in masks]
    checks = dict(n=n, masks=0, sweeps=0, sharp=0, attained=0, infeasible=0,
                  queries=0, nonempty=0, proof_rows=0, partition_witnesses=0)
    for z in masks:
        for a in subsets[z]:
            instance = Instance(n, n, 0, 0, frozenset(), a, z)
            checks['masks'] += 1
            family = [g for g in subsets[z] if a & ~g == 0]
            dp = Partitions(instance)
            old = Profiles(instance)
            reader = Reader(instance)
            for j, entry in enumerate(dp.limits):
                graph, _, report = advance(instance, j)
                best = max((size(g) for g in family if matching[g] <= j), default=-1)
                need(size(graph) == best == size(old.small_matching[j]) ==
                     (-1 if entry is None else entry[0]), 'profile disagreement')
                if graph is not None:
                    need(graph in family and matching[graph] <= j, 'fixed-limit graph')
                    _, r, h = entry
                    full, blocks = dp.recover(r, h)
                    need(full in family and size(full) == best and matching[full] <= j,
                         'dense reconstruction')
                    checks['attained'] += 1
                checks['sweeps'] += 1
                if a == 0:
                    need(report['trials'] == report['maximum'], 'sharpness')
                    checks['sharp'] += 1
            for (t, d), row in counts.items():
                all_cases = n <= 3 or extended
                for s in (range(size(z)+d+2) if all_cases else (size(z)+d,)):
                    visible = {g: frozenset(q for q in row[g] if q <= s) for g in family}
                    options = range((t+d+1)//2, min(s, size(z)+d)+1)
                    if all_cases:
                        targets = (frozenset(q for i, q in enumerate(options) if k >> i & 1)
                                   for k in range(1 << len(options)))
                    else:
                        targets = [visible[a]]
                    for target in targets:
                        x = Instance(n, t, d, s, target, a, z)
                        desired = max((size(g) for g in family if visible[g] <= target), default=-1)
                        proof = dp.issue(x)
                        value = reader.verify(x, proof)
                        old_graph, _, gaps = old.query(x)
                        need(size(old_graph) == desired == (-1 if value is None else value)
                             and len(gaps) <= 2, 'capacity disagreement')
                        if value is not None:
                            need(proof[0][0] in family and visible[proof[0][0]] <= target,
                                 'bad returned graph')
                            checks['partition_witnesses'] += proof[0][1] is not None
                        else:
                            checks['infeasible'] += 1
                        checks['queries'] += 1
                        checks['nonempty'] += bool(proof[1])
                        checks['proof_rows'] += len(proof[1])
    return checks


def rejected(reader, x, fake):
    try:
        reader.verify(x, fake)
    except ValueError:
        return 1
    raise ArithmeticError(('accepted mutation', fake))


def examples():
    rows = []
    for s in (7, 10):
        x = Instance(6, 4, 3, s, frozenset([6, 7]), 0, 32767)
        cert = json.loads(json.dumps(Partitions(x).issue(x)))
        reader = Reader(x)
        cap = reader.verify(x, cert)
        need(cap == {7: 5, 10: 4}[s], 'example')
        rows.append(dict(s=s, capacity=cap, proof=cert, records=len(cert[1])))
    x = Instance(6, 4, 3, 7, frozenset([6, 7]), 0, 32767)
    reader = Reader(x)
    lower, proof = rows[0]['proof']
    deleted = decreased = 0
    for i, (r, h, p) in enumerate(proof):
        other = proof[:i]+proof[i+1:]
        deleted += rejected(reader, x, [lower, other])
        if p:
            decreased += rejected(reader, x, [lower, other+[[r, h, p-1]]])
    bad = [[None, []], [lower, proof+proof[:1]], [lower, proof+[[0, 0, 6]]],
           [lower, [[64, 0, 4]]], [lower, [[True, 0, 1]]], [lower, [[1, 0, -1]]],
           [[True, None], proof], [[lower[0], None], proof], [[lower[0], [32, []]], proof],
           [[lower[0], [32, [1, 2, 4, 8, 8]]], proof],
           [[lower[0], [32, [3, 4, 8, 16]]], proof],
           [[lower[0], [0, [1, 2, 4, 8, 16, 32]]], proof],
           [[32767, None], []], [lower, []], [lower], [lower, 'bad']]
    return dict(examples=rows, deleted=deleted, decreased=decreased,
                other_mutations=sum(rejected(reader, x, q) for q in bad))


def stress(extended):
    rows = []
    cases = [(6, 1), (8, 2), (12, 1), (12, 2)]
    if extended:
        cases += [(24, 1), (48, 1), (14, 3)]
    for n, j in cases:
        M = n*(n-1)//2
        t = 2*(j+1)
        target = frozenset(range(j+2, M+1))
        x = Instance(n, t, 0, M, target, 0, (1 << M)-1)
        graph, _, report = advance(x, j)
        c = size(graph)
        expected = max(j*(2*j+1), j*(2*n-j-1)//2)
        need(c == expected, 'complete mask')
        possible, _, _ = advance(x, j, c)
        need(size(possible) == c, 'witness at equality')
        impossible, table, sparse = advance(x, j, c+1)
        need(impossible is None, 'upper threshold')
        if n <= 12:
            proof = Partitions(x).issue(x)
            need(proof[1] == table and Reader(x).verify(x, proof) == c, 'certificate')
        rows.append(dict(n=n, j=j, matching_max=c, unpruned=report, upper=sparse))
    return rows


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--full']), 'unknown option')
    full = bool(sys.argv[1:])
    result = dict(**examples(), small=[small(n, full) for n in (2, 3, 4)],
                  stress=stress(full))
    print(json.dumps(result, sort_keys=True, indent=2))
