"""Finite support-language comparison, canonical words, and extra-row projections."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import runpy


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Pair states: absent, x = 0, 0 < x < 1/2, x = 1/2, 1/2 < x < 1, x = 1.
# Observations: absent, A alone, B alone, both.
PAIRS = range(6)
SLOPES = range(7)
LABEL = (0, 1, 3, 3, 3, 2)
CODES = tuple(product((0, 1), range(4)))


def geometric(pair, extra, cell):
    """Return possible outgoing states, before observing the pair label.

    Ratio indices 0..4 are shifted up by one for the absent state.
    Endpoint indices -1 and 5 denote the tails outside the unit interval.
    """
    g = 5 - cell
    if pair == 0:
        if not extra:
            return (0,)
        return (g + 1,) if 0 <= g <= 4 else ()
    h = (2, 3, 4, 5, 5)[pair - 1]
    if not extra or g == h:
        return (h + 1,) if h <= 4 else ()
    a, b = sorted((g, h))
    return tuple(j + 1 for j in range(5)
                 if a < j < b or (j % 2 and j in (a, b)))


def mask(states):
    value = sum(1 << s for s in set(states))
    # The last two singleton states have identical future transitions.
    return 16 if value == 32 else value


def reachable(start, alphabet, move):
    """Breadth first numbering, one row for every reachable state."""
    states, index, table = [start], {start: 0}, []
    for state in states:
        row = []
        for symbol in alphabet:
            target = move(state, symbol)
            if target not in index:
                index[target] = len(states)
                states.append(target)
            row.append(index[target])
        table.append(tuple(row))
    return states, table


def reduce_dfa(table, accept):
    """Refine the acceptance partition to a stable right congruence."""
    classes = list(accept)
    while True:
        ids = {}
        refined = []
        for q, row in enumerate(table):
            signature = classes[q], tuple(classes[j] for j in row)
            refined.append(ids.setdefault(signature, len(ids)))
        if len(set(classes)) == len(ids):
            break
        classes = refined
    first = [refined.index(i) for i in range(len(ids))]
    reduced = [tuple(refined[j] for j in table[q]) for q in first]
    final = [accept[q] for q in first]
    for q, row in enumerate(table):
        require(final[refined[q]] == accept[q], "acceptance mismatch")
        require(reduced[refined[q]] == tuple(refined[j] for j in row), "edge mismatch")
    return reduced, final


def pair_dfa():
    subsets = (0, 1, 2, 4, 8, 16, 28)
    observations = {}
    for s, a in product(subsets, SLOPES):
        row = tuple(mask(j for i in PAIRS if s >> i & 1
                         for j in geometric(i, paid, a) if LABEL[j] == label)
                    for paid, label in CODES)
        require(set(row) <= set(subsets), "subset closure")
        observations[s, a] = row

    def move(pairs, symbols):
        a, b = symbols
        return frozenset((r, t) for s, u in pairs
                         for r, t in zip(observations[s, a], observations[u, b])
                         if r or t)

    initial = [mask(i for i in PAIRS if LABEL[i] == j) for j in range(4)]
    states, table = reachable(frozenset(zip(initial, initial)),
                              tuple(product(SLOPES, repeat=2)), move)
    equal = [all(s != 0 and t != 0 for s, t in pairs) for pairs in states]
    reduced, final = reduce_dfa(table, equal)
    return len(states), reduced, final


def canonical_dfa(paired, equal):
    def move(state, letter):
        diagonal, earlier = state
        start = 7 * letter
        smaller = set(paired[diagonal][start:start + letter])
        for q in earlier:
            smaller.update(paired[q][start:start + 7])
        return paired[diagonal][start + letter], frozenset(smaller)

    states, table = reachable((0, frozenset()), SLOPES, move)
    first = [not any(equal[q] for q in earlier) for _, earlier in states]
    reduced, final = reduce_dfa(table, first)
    return len(states), reduced, final


def accept_word(word, table, final):
    q = 0
    for letter in word:
        q = table[q][letter]
    return final[q]


def count(table, final):
    vectors = [tuple(map(int, final))]
    for _ in range(32):
        v = vectors[-1]
        vectors.append(tuple(sum(v[q] for q in row) for row in table))
    # A full vector identity, propagated by applying the same linear map.
    for a, b, c, d, e in zip(*(vectors[k] for k in (8, 7, 6, 5, 3))):
        require(a == 6*b + c - 14*d + 8*e, "vector recurrence")
    counts = [v[0] for v in vectors]
    require(counts[:8] == [1, 5, 31, 177, 1014, 5835, 33586, 193411], "initial counts")
    return counts


def project(counts, letter):
    """For each state, bit k records attainability with k positive extra rows."""
    out = [0] * 6
    for i, paid in product(PAIRS, (0, 1)):
        for j in geometric(i, paid, letter):
            out[j] |= counts[i] << paid
    return tuple(out)


def active(counts):
    result = 0
    for cost_mask in counts[1:]:
        result |= cost_mask
    return result


def extra_counts(word):
    counts = (1,) * 6
    for letter in word:
        counts = project(counts, letter)
    return active(counts)


def first_gap():
    states = {(1,) * 6}
    summary = []
    for m in range(1, 8):
        states = {project(s, a) for s in states for a in SLOPES}
        sets = {active(s) for s in states}
        # A nonzero mask with consecutive ones becomes a power of two
        # after adding its lowest set bit.
        gaps = [x for x in sets if x and (x + (x & -x)).bit_count() != 1]
        require(bool(gaps) == (m == 7), "first noninterval projection")
        summary.append([m, len(states), len(sets), len(gaps)])
    require(extra_counts((2, 0, 6, 6, 2, 0, 5)) == 10, "missing middle")
    return summary


def encode(k, bits):
    """Bit j-1 requests count j. Padding is on the left."""
    length = 2*k + k % 2
    if not bits:
        return (0,) * length
    word = [2, 0]
    j = bits.bit_length()
    while j:
        if bits >> (j - 1) & 1:
            word.append(2)
            j -= 1
        elif j == 1:
            word.append(6)
            j -= 1
        elif not bits >> (j - 2) & 1:
            word.extend((6, 6, 2, 0))
            j -= 2
        else:
            word.extend((6, 2, 0))
            j -= 1
    return (0,) * (length - len(word)) + tuple(word)


def sharp_bound():
    """Read cells right to left. None denotes an unavailable transition."""
    infinity = float("inf")
    start = (infinity, 0, 0, 0, 0, 0)
    states = [None, start]
    # State 0 absorbs when the absent pair already minimizes the cost.
    table = [[(0, 0)] * 7]
    for state in states:
        if state is None:
            continue
        row = []
        for a in SLOPES:
            raw = tuple(min((paid + state[j] for paid in (0, 1)
                             for j in geometric(i, paid, a)), default=infinity)
                        for i in PAIRS)
            cost = min(raw)
            if cost == infinity:
                row.append(None)
            elif raw[0] == cost:
                row.append((0, cost))
            else:
                target = tuple(x - cost for x in raw)
                if target not in states:
                    states.append(target)
                row.append((states.index(target), cost))
        table.append(row)
    require(len(states) == len(table) == 16, "reverse closure")
    require(all(any(row) for row in table), "nonempty choices")
    active_states = (1, 2, 5, 6, 9, 12)
    values = [[0] * len(table)]
    for _ in range(8):
        v = values[-1]
        values.append([max(v[j] + fee for j, fee in filter(None, row)) for row in table])
    for i, row in enumerate(table):
        if i in active_states:
            require(values[8][i] == values[4][i] + 2, "period shift")
            require(any(j in active_states and values[4][j] + fee == values[5][i]
                        for j, fee in filter(None, row)), "maximizer within growing set")
        else:
            require(all(j not in active_states for j, _ in filter(None, row)), "closed complement")
            require(values[4][i] == values[5][i], "fixed complement")
    for m, v in enumerate(values):
        require(v[1] == 2*(m // 4) + int(m % 4 == 3), "sharp bound")
    return dict(reachable=len(states), growing=active_states,
                initial_values=[v[1] for v in values],
                step_four=values[4], step_five=values[5], step_eight=values[8])


def cross_checks(table, final, counts):
    src = Path(__file__).resolve().parents[1] / "coefficient-stability" / "check.py"
    previous = runpy.run_path(str(src))
    cone, unions = previous["cone"], previous["unions"]
    slopes = (-2, -1, Fraction(-1, 2), 0, Fraction(1, 2), 1, 2)
    examples = 0
    for length in range(1, 5):
        languages = set()
        for word in product(SLOPES, repeat=length):
            rays = cone([slopes[d] for d in word])
            key = frozenset(rays)
            require(accept_word(word, table, final) == (key not in languages),
                    "independent canonical test")
            languages.add(key)
            costs = {(r >> (2*length + 2)).bit_count() for r in unions(rays)}
            require(extra_counts(word) == sum(1 << d for d in costs), "projection")
            examples += 1
        require(len(languages) == counts[length], "family count")

    subsets = 0
    for k in range(1, 7):
        for bits in range(1 << k):
            word = encode(k, bits)
            require(len(word) == 2*k + k % 2, "common length")
            require(extra_counts(word) == bits << 1, "arbitrary projection")
            rays = cone([slopes[d] for d in word])
            costs = {(r >> (2*len(word) + 2)).bit_count() for r in rays}
            require(sum(1 << d for d in costs) == bits << 1, "minimal projection")
            subsets += 1
    return {"all_words_up_to_length_four": examples, "encoded_subsets_through_k_six": subsets}


def run():
    raw, paired, equal = pair_dfa()
    before, table, final = canonical_dfa(paired, equal)
    sizes = [raw, len(paired), before, len(table)]
    require(sizes == [786, 25, 54, 10], "automaton sizes")
    counts = count(table, final)
    return dict(state_counts=sizes, start=0, accepting=[i for i, v in enumerate(final) if v],
                transitions=["".join(map(str, row)) for row in table],
                families_by_length=counts, projection_summary=first_gap(),
                largest_minimum=sharp_bound(),
                cross_checks=cross_checks(table, final, counts))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
