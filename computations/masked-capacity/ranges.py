"""Compare one-query reduction with direct simultaneous tests at every parameter."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from box import issue, reduce_query
from switches import Direct, need, rejected, subsets
from switchproof import check_range
from windows import Window


def exercise(n, full):
    edges = list(combinations(range(n), 2))
    result = Counter()
    for z in range(1 << len(edges)):
        if n == 5 and z != 1023:
            continue
        weights = tuple((k*k+z) % 11 for k in range(len(edges)))
        direct = Direct(n, z, weights)
        for h in subsets(z):
            if n == 4 and not full and h != z:
                continue
            for e in ([0] if n == 5 or (n == 4 and not full) else subsets(h)):
                window = Window(n, e, h, z)
                below = [e | p for p in subsets(h ^ e)]
                above = [h | p for p in subsets(z ^ h)]
                result['centers'] += 1
                for b in (n, n+1):
                    p = b-n
                    q = b-2
                    for top in sorted({b//2, (b+1)//2, b, z.bit_count()+q+1}):
                        args = (b, p, q, 0, top)
                        valid = []
                        widths = []
                        for d in range(p, q+1):
                            raw = direct.hits(b-d, d)
                            ok = set(below+above)
                            for s in range(top+1):
                                cap = (1 << (s+1))-1
                                ok = {g for g in ok if raw[g] & cap == raw[h] & cap}
                                result['settings'] += 1
                            valid.append(ok)
                            widths.append(max(g.bit_count() for g in above if g in ok)
                                          -min(g.bit_count() for g in below if g in ok))
                        common = set.intersection(*valid)
                        chosen, d = reduce_query(window, *args)
                        proof = chosen.issue(b-d, d, top)
                        width = check_range(n, e, h, z, *args, [chosen.z, d, proof])
                        small = [g for g in below if g in common]
                        large = [g for g in above if g in common]
                        best = max(map(int.bit_count, large))-min(map(int.bit_count, small))
                        need(proof[0] in small and proof[1] in large and best == width, 'width')
                        weight = direct.weight
                        l, u, score = chosen.weighted(b-d, d, top, weights)
                        need(l in small and u in large, 'weighted validity')
                        need(score == max(map(weight.get, large))-min(map(weight.get, small)),
                             'weighted optimum')
                        result['ranges'] += 1
                        result['mask_restricted'] += chosen.z != z
                        result['strict_loss'] += width < min(widths)
                        need(max(widths) == max(widths[0], widths[-1]), 'endpoint maximum')
    return dict(result)


def example():
    x = 3, 0, 1, 7, 3, 0, 1, 0, 2
    proof = issue(*x)
    need(check_range(*x, proof) == 0, 'joint example')
    widths = []
    for d in (0, 1):
        y = (3, 0, 1, 7, 3, d, d, 0, 2)
        widths.append(check_range(*y, issue(*y)))
    need(widths == [1, 2], 'separate answers')
    bad = [issue(3, 0, 1, 7, 3, d, d, 0, 2) for d in (0, 1)]
    bad += [[7, 1, proof[2]], [1, 0, proof[2]], [1, True, proof[2]]]
    errors = sum(rejected(check_range, *x, y) for y in bad)
    errors += rejected(check_range, *x[:-1], -1, proof)
    return dict(inputs=x, certificate=proof, widths=widths, rejected=errors)


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--full']), 'option')
    full = bool(sys.argv[1:])
    data = {n: exercise(n, full) for n in range(2, 6 if full else 5)}
    print(json.dumps(dict(example=example(), tests=data), sort_keys=True, indent=2))
