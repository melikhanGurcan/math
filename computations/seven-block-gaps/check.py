"""A two-sided finite calculation of every gapped projection at length seven."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from pathlib import Path
import runpy
import sys


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


# Representatives in slope order. State zero is an absent pair.
SLOPES = (-2, -1, F(-1, 2), 0, F(1, 2), 1, 2)
REPS = (None, 0, F(1, 4), F(1, 2), F(3, 4), 1)
DIGITS = range(7)
STATES = range(6)


def atom(x):
    if x == 0:
        return 1
    if 0 < x < F(1, 2):
        return 2
    if x == F(1, 2):
        return 3
    if F(1, 2) < x < 1:
        return 4
    if x == 1:
        return 5
    return None


def edges(digit):
    """Output fractions for a fixed input and all choices of extra mass."""
    v = (1 - F(SLOPES[digit])) / 2
    for i, x in enumerate(REPS):
        if x is None:
            yield i, 0, 0
            if atom(v) is not None:
                yield i, atom(v), 1
            continue
        u = x + F(1, 2)
        if atom(u) is not None:
            yield i, atom(u), 0
        if u == v:
            if atom(u) is not None:
                yield i, atom(u), 1
            continue
        lo, hi = sorted((u, v))
        # A positive extra mass realizes precisely the open segment.
        for state in (1, 3, 5):
            if lo < REPS[state] < hi:
                yield i, state, 1
        for state in (2, 4):
            if max(lo, REPS[state - 1]) < min(hi, REPS[state + 1]):
                yield i, state, 1


TABLE = tuple(tuple(edges(d)) for d in DIGITS)


def forward(prefix):
    # All initial states are free, including absence.
    costs = (1,) * 6
    for digit in prefix:
        nxt = [0] * 6
        for i, j, fee in TABLE[digit]:
            nxt[j] |= costs[i] << fee
        costs = nxt
    return tuple(costs)


def backward(tail):
    # Only paths with positive final mass are certificates.
    costs = (0, 1, 1, 1, 1, 1)
    for digit in reversed(tail):
        prev = [0] * 6
        for i, j, fee in TABLE[digit]:
            prev[i] |= costs[j] << fee
        costs = prev
    return tuple(costs)


@cache
def join(left, right):
    mask = 0
    for a, b in zip(left, right):
        for cost in range(4):
            if a & (1 << cost):
                mask |= b << cost
    return mask


def rule(prefix, tail, m):
    """Return the last count of a gapped set, or zero for no gap."""
    a, b, c = prefix
    d, e, f, g = tail
    if d != 6 or (a < 5 and b < 3 and c == 0):
        return 0
    if e < 3 and f == 0 and 2 <= g <= 5:
        return m + 2
    if c < 5 and e == 0 and f == 6 and 1 <= g <= 5:
        return m + 4
    if b < 5 and c < 3 and e == 6:
        if (f, g) in ((0, 1), (1, 1), (2, 1), (3, 0)):
            return m + 3
        if (f == 0 and 2 <= g <= 5) or (f == 6 and 1 <= g <= 5):
            return m + 4
    return 0


# Rows and columns are indexed by the maxima 3 through 7.
# A separate calculation with --full verifies these frequencies.
JOINT = ((492, 0, 0, 0, 0),
         (272, 240, 0, 0, 0),
         (76, 740, 2736, 0, 0),
         (8, 98, 268, 80, 0),
         (0, 4, 89, 477, 676))


def check(full=False):
    solver = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                                "coefficient-stability" / "check.py"))

    def direct(word, sample=False):
        minimal = solver["cone"]([SLOPES[i] for i in word])
        # Project the minimal supports before taking their nonempty unions.
        masks = {0}
        for r in minimal:
            extras = r >> (2 * len(word) + 2)
            masks |= {s | extras for s in masks}
        # A minimal support with no extras is a valid zero-count witness.
        if not any(r >> (2 * len(word) + 2) == 0 for r in minimal):
            masks.remove(0)
        if sample:
            return dict(word="".join(map(str, word)), minimal_supports=len(minimal),
                        maximum_minimal=max((m >> (2 * len(word) + 2)).bit_count()
                                            for m in minimal))
        return {m.bit_count() for m in masks}, {
            (r >> (2 * len(word) + 2)).bit_count() for r in minimal
        }

    tails = [(w, backward(w)) for w in product(DIGITS, repeat=4)]
    fine, coarse, witnesses = Counter(), Counter(), {}
    joint = Counter()
    checked = guarded = narrow = 0
    for pre in product(DIGITS, repeat=3):
        left = forward(pre)
        m = max(v.bit_length() - 1 for v in left[1:])
        counts = direct(pre)[0]
        require(m == max(counts, default=-1), "prefix maximum")
        for tail, right in tails:
            checked += 1
            observed = join(left, right)
            has_gap = observed != 0 and (observed + (observed & -observed)).bit_count() > 1
            k = rule(pre, tail, m)
            require(has_gap == bool(k), "gap criterion")
            if k:
                require(3 <= k <= 7 and observed == (1 << (k+1)) - 6, "gapped spectrum")
                fine[k] += 1
                if tail[-1] not in (2, 4):
                    coarse[k] += 1
                if k not in witnesses:
                    word = pre + tail
                    require(direct(word)[0] == {1, *range(3, k + 1)}, "sampled gapped word")
                    witnesses[k] = direct(word, sample=True)
                if full:
                    all_counts, minimal = direct(pre + tail)
                    require(all_counts == {1, *range(3, k + 1)}, "all counts by integer rays")
                    top = max(minimal)
                    require(3 <= top <= k and minimal == {1, *range(3, top + 1)},
                            "minimal counts by integer rays")
                    joint[k, top] += 1
            a, b, c = pre
            d, e, f, g = tail
            if a < 3 and b == 0 and e < 3 and f == 0:
                guarded += 1
                prediction = set()
                if 1 <= g <= 5:
                    prediction.add(1)
                if d == 5 and g >= 2:
                    prediction.add(2)
                if c >= 1 and d == 6 and g >= 2:
                    prediction.add(3)
                require(observed == sum(1 << j for j in prediction), "two barriers")
                narrow += bool(k)
                # One pair of barrier representatives for each free triple.
                if a == e == 2:
                    require(direct(pre + tail) == (prediction, prediction), "integer rays")
    require(checked == 7**7 and guarded == 9 * 7**3 and narrow == 216, "coverage")
    example = (2, 0, 6, 6, 2, 0, 5)
    rays = solver["cone"]([SLOPES[i] for i in example])
    supports = solver["unions"](rays)
    require(len(rays) == 3 and len(supports) == 7, "triangle")
    if full:
        result = tuple(tuple(joint[i, j] for j in range(3, 8)) for i in range(3, 8))
        require(result == JOINT, "joint frequencies")
        print("Checked all 6,256 gapped words by integer rays.", file=sys.stderr)
    return dict(words=checked, coarse_words=5 * 7**6,
                with_two_barriers=guarded, gapped_with_two_barriers=narrow,
                gapped_words_by_maximum=dict(fine),
                gapped_coarse_words_by_maximum=dict(coarse),
                examples_by_maximum=witnesses,
                direct_prefix_checks=343, direct_guarded_triples=343,
                direct_gap_examples=len(witnesses))


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--full"]), "usage: check.py [--full]")
    print(json.dumps(check(bool(sys.argv[1:])), sort_keys=True, indent=2))
