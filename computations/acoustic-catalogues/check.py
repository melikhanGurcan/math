"""Exact synthetic pulse catalogues. All input constants are integers.
The sweep uses doubled variables. The independent continuous test projects
the common feasible region onto the wall coordinate by elimination.
"""
from dataclasses import dataclass, replace
from itertools import combinations, product
from math import comb
import json


def require(condition, label):
    if not condition:
        raise ValueError(label)


@dataclass(frozen=True)
class Case:
    a: tuple                 # window centres at receiver zero
    b: tuple                 # window centres at receiver one
    sites: tuple
    wall: tuple              # bounds on W = twice the wall position
    clock: tuple = (-2, 2)
    radius: int = 1

    def validate(self):
        require(all(type(x) is int for x in self.a + self.b + self.sites +
                    self.wall + self.clock + (self.radius,)), "integer inputs")
        require(self.radius > 0 and len(self.sites) == len(set(self.sites)), "sites")
        require(self.wall[0] <= self.wall[1] and self.clock[0] <= self.clock[1],
                "box bounds")
        require(all(x > 1 and 2*x + 2*self.radius < self.wall[0]
                    for x in self.sites), "two distinct arrivals per site")
        for t in (self.a, self.b):
            require(len(t) >= 2 and all(y-x > 2*self.radius for x, y in zip(t, t[1:])),
                    "closed windows must be disjoint")


def grid(interval):
    return range(2*interval[0], 2*interval[1]+1)


def bit(i):
    return 1 << i


def target(case):
    return bit(len(case.a) + len(case.b)) - 1


def gridded(case):
    """For each grid point report each site's list of feasible masks."""
    n = len(case.a)
    rr = 2*case.radius
    for c in grid(case.clock):
        # A pulse received at zero at time t reaches receiver one at t-1+c/2.
        events = []
        for i, a in enumerate(case.a):
            for j, b in enumerate(case.b):
                left = max(2*a, 2*b + 2 - c) - rr
                right = min(2*a, 2*b + 2 - c) + rr
                if left <= right:
                    events.append((i, j, left, right, bit(i) | bit(n+j)))
        options = {w: [[] for _ in case.sites] for w in grid(case.wall)}
        for i, j, lo, hi, m in events:
            for k, l, lower, upper, q in events:
                if i >= k or j >= l:
                    continue
                for site, x in enumerate(case.sites):
                    first = max(2*case.wall[0], 4*x + lower - hi)
                    last = min(2*case.wall[1], 4*x + upper - lo)
                    for w in range(first, last+1):
                        options[w][site].append(m | q)
        for w, groups in options.items():
            key = tuple(tuple(group) for group in groups)
            yield w, c, key


def signatures(case):
    """Retain one location per distinct signature and flag integer realizability."""
    out = {}
    for w, c, key in gridded(case):
        out.setdefault(key, [(w, c), False])
        if w % 2 == c % 2 == 0:
            out[key][1] = True
    return out


def smallest(groups, full):
    """At each covered set keep one path of minimum length."""
    cost = {0: ()}
    for i, group in enumerate(groups):
        nxt = cost.copy()
        for mask in group:
            for prev, path in cost.items():
                now = prev | mask
                if now not in nxt or len(nxt[now]) > len(path) + 1:
                    nxt[now] = path + ((i, mask),)
        cost = nxt
    return cost.get(full)


def direct_check(case, w, c, path):
    """Recover emission times and re-evaluate all four arrivals per selected site."""
    n = len(case.a)
    r = 2*case.radius
    seen = 0
    pulses = []
    for i, mask in path:
        x = case.sites[i]
        shifts = (2*x, w - 2*x, 2*x - 2 + c, w - 2*x - 2 + c)
        labels = [j for j in range(n+len(case.b)) if mask & bit(j)]
        require(len(labels) == 4 and labels[1] < n <= labels[2], "mask")
        centres = [2*(case.a+case.b)[j] for j in labels]
        e = max(t - r - s for t, s in zip(centres, shifts))
        require(all(abs(e + s - t) <= r for t, s in zip(centres, shifts)), "pulse")
        seen |= mask
        pulses.append((x, e))
    require(seen == target(case) and len({x for x, _ in pulses}) == len(path),
            "coverage")
    return dict(twice_W=w, twice_clock=c, sites_and_twice_emissions=sorted(pulses))


def possibilities(branch, case):
    """Cheap outer bound before minimum size is known."""
    active = [i for i, g in enumerate(branch) if g]
    all_peaks = 0
    for i in active:
        for mask in branch[i]:
            all_peaks |= mask
    if all_peaks != target(case):
        return set()
    return set(range((max(len(case.a), len(case.b)) + 1)//2, len(active)+1))


def local_counts(groups, full):
    """Independent product traversal at a fixed signature, including absence."""
    found = set()
    for pattern in product(*[(0,) + tuple(g) for g in groups if g]):
        got = total = 0
        for pick in pattern:
            got |= pick
            total += int(pick != 0)
        if got == full:
            found.add(total)
    return found


def sweep(case):
    record = signatures(case)
    full = target(case)
    solved = []
    witnesses = {}
    integer_only = set()
    for groups, ((w, c), integer) in record.items():
        possible = possibilities(groups, case)
        low = smallest(groups, full)
        counts = set()
        if low is not None:
            extra = [(i, g[0]) for i, g in enumerate(groups)
                     if g and i not in {k for k, _ in low}]
            for j in range(len(extra)+1):
                path = low + tuple(extra[:j])
                solution = direct_check(case, w, c, path)
                counts.add(len(path))
                witnesses.setdefault(len(path), solution)
        require(counts == local_counts(groups, full) and counts <= possible, "interval")
        solved.append((possible, counts))
        if integer:
            integer_only.update(counts)
    # Evaluate every prefix, including the initial state and the last signature.
    lower = set()
    exact = set(witnesses)
    trace = []
    complete = 0
    previous = set(range(1, len(case.sites)+1))
    for j in range(len(solved)+1):
        if j:
            lower.update(solved[j-1][1])
        upper = lower.union(*(entry[0] for entry in solved[j:]))
        require(lower <= exact <= upper <= previous, "prefix bounds")
        require(lower != upper or lower == exact, "closure")
        previous = upper
        if lower == upper:
            complete += 1
        state = [sorted(lower), sorted(upper)]
        if not trace or state != trace[-1][1:]:
            trace.append([j, *state])
    require(lower == previous == exact, "finished")
    return dict(counts=sorted(exact), integer_only=sorted(integer_only),
                signatures=len(record), first_closure=len(record)+1-complete,
                changes=trace, witnesses=witnesses)


# Independent continuous oracle. Label four paths directly and eliminate
# each emission time. Store strips for W, c, W+c, and c-W, respectively.
def strips(case, x):
    error = 2*case.radius
    for i, j in combinations(range(len(case.a)), 2):
        pa, pb = case.a[i] - x, case.a[j] + x
        w = pb - pa
        if w+error < case.wall[0] or w-error > case.wall[1]:
            continue
        for k, l in combinations(range(len(case.b)), 2):
            pc, pd = case.b[k] + 1 - x, case.b[l] + 1 + x
            line = (max(w, pd-pc)-error, min(w, pd-pc)+error,
                    max(pc-pa, pd-pb)-error, min(pc-pa, pd-pb)+error,
                    pd-pa-error, pd-pa+error, pc-pb-error, pc-pb+error)
            labels = frozenset(((0, i), (0, j), (1, k), (1, l)))
            yield labels, line


def intersection(left, right):
    return tuple((min if i % 2 else max)(u, v)
                 for i, (u, v) in enumerate(zip(left, right)))


def nonempty(s):
    # Lower envelopes of c have slopes 0,-1,1 as functions of W.
    # Compare every lower bound with every upper bound on c.
    low, high = 2*s[0], 2*s[1]
    for i, u in enumerate((0, -1, 1)):
        for j, v in enumerate((0, -1, 1)):
            diff = s[3 + 2*j] - s[2 + 2*i]
            if u == v:
                if diff < 0:
                    return False
            elif u < v:
                low = max(low, 2*diff//(u-v))
            else:
                high = min(high, 2*diff//(u-v))
    return low <= high


def continuous(case, separate_wall=False, separate_clock=False):
    """Exhaust the optional site/label choices. Reject infeasible prefixes."""
    low, high = case.wall
    lo, hi = case.clock
    initial = (low, high, lo, hi, low+lo, high+hi, lo-high, hi-low)
    patterns = []
    for x in case.sites:
        group = []
        for labels, strip in strips(case, x):
            if not nonempty(intersection(initial, strip)):
                continue
            if separate_wall or separate_clock:
                # Project this site's feasible polygon to the remaining shared axis.
                s = intersection(initial, strip)
                u, v, a, b, f, g, p, q = s
                if separate_wall and separate_clock:
                    strip = initial
                elif separate_wall:
                    # doubled clock bounds, shared variable only
                    strip = (0, 0, max(2*a, 2*(u+p), 2*(f-v), f+p),
                             min(2*b, 2*(v+q), 2*(g-u), g+q), 0, 0, 0, 0)
                else:
                    strip = (max(2*u, 2*(f-b), 2*(a-q), f-q),
                             min(2*v, 2*(g-a), 2*(b-p), g-p), 0, 0, 0, 0, 0, 0)
            group.append((labels, strip))
        patterns.append(group)
    n = len(case.a)+len(case.b)
    answers = set()
    visited = 0

    def visit(i, selected, covered, region):
        nonlocal visited
        if i == len(patterns):
            visited += 1
            if len(covered) == n:
                answers.add(selected)
            return
        visit(i+1, selected, covered, region)
        for new, test in patterns[i]:
            refined = intersection(region, test)
            valid = (refined[0] <= refined[1] and refined[2] <= refined[3]
                     if separate_wall or separate_clock else nonempty(refined))
            if valid:
                visit(i+1, selected+1, covered | new, refined)

    if separate_wall != separate_clock:
        initial = ((0, 0, 2*lo, 2*hi, 0, 0, 0, 0) if separate_wall
                   else (2*low, 2*high, 0, 0, 0, 0, 0, 0))
    visit(0, 0, frozenset(), initial)
    return sorted(answers), visited


def forest(n, k):
    # n-k stars. Use consecutive disjoint pairs, then one final star.
    offset = 2*(n-k-1)
    return ([(i, i+1) for i in range(0, offset, 2)] +
            [(offset, j) for j in range(offset+1, n)])


def build(n, counts, ruler=None):
    m = max(1, len(counts))
    ticks = tuple(2**i-1 for i in range(n)) if ruler is None else ruler
    require(len({y-x for x, y in combinations(ticks, 2)}) == comb(n, 2), "ruler")
    stride = 8*m + 8
    time = tuple(stride*t for t in ticks)
    base = time[-1]+12
    sites = tuple((base + 8*j - time[b]+time[a])//2
                  for j, k in enumerate(counts) for a, b in forest(n, k))
    offset = base+8*m+64
    a = tuple(offset+t for t in time)
    return Case(a, tuple(t-1 for t in a), sites or (2,), (base-2, base+8*(m-1)+2))


def relaxed(case, separate_wall, separate_clock):
    # Retain the common coordinates, then take a union independently per site.
    alternatives = {}
    for w, c, key in gridded(case):
        group = (None if separate_wall else w, None if separate_clock else c)
        pool = alternatives.setdefault(group, [set() for _ in case.sites])
        for i, masks in enumerate(key):
            pool[i].update(masks)
    values = set()
    for masks in alternatives.values():
        values.update(local_counts(masks, target(case)))
    expected, _ = continuous(case, separate_wall, separate_clock)
    require(sorted(values) == expected, "separate parameters")
    return expected


def six():
    return build(6, (3, 5), (0, 1, 4, 10, 12, 17))


def shift(case, left, right):
    def moved(t, p):
        require(len(t) == len(p), "displacements")
        return tuple(x+d for x, d in zip(t, p))
    return replace(case, a=moved(case.a, left), b=moved(case.b, right))


def verify(case, expected=None):
    case.validate()
    result = sweep(case)
    counts, total = continuous(case)
    require(counts == result["counts"], "continuous and gridded counts")
    if expected is not None:
        require(counts == list(expected), "construction")
    result["continuous_assignments"] = total
    return result


def details(case, expected):
    rec = verify(case, expected)
    for key, a, b in (("separate_walls", True, False),
                      ("separate_clocks", False, True), ("both_separate", True, True)):
        rec[key] = relaxed(case, a, b)
        require(set(rec["counts"]) <= set(rec[key]), "relaxation")
    return dict(inputs=vars(case), **rec)


def summary(examples):
    total = len(examples)
    hist = {}
    for rec in examples:
        entries = ",".join(map(str, rec["counts"])) or "empty"
        hist[entries] = hist.get(entries, 0) + 1
    return dict(cases=total, counts=hist,
                assignments=sum(rec["continuous_assignments"] for rec in examples),
                signatures=sum(rec["signatures"] for rec in examples),
                early=sum(rec["first_closure"] < rec["signatures"] for rec in examples),
                prefixes=sum(1+rec["signatures"] for rec in examples),
                closure_index_sum=sum(rec["first_closure"] for rec in examples))


def main():
    example = six()
    p = (1, -1, -1, 1, -1, 1)
    q = (3, 3, -3, -3, 3, 3)
    half = Case((99, 146, 201, 237, 300, 326, 401, 418),
                (100, 147, 199, 235, 301, 326, 399, 417),
                (2, 7, 12, 17), (50, 51), (0, 1))
    table = dict(nominal=details(example, (3, 5)),
                 boundary=details(shift(example, p, p), (3, 4, 5)),
                 inconsistent=details(shift(example, (0,)*6, q), ()),
                 half_grid=details(half, (4,)))
    require(table["nominal"]["separate_walls"] == list(range(3, 9)), "wall")
    require(table["inconsistent"]["separate_clocks"] == [3], "clock")
    require(not table["half_grid"]["integer_only"], "integer grid")
    require([(w, c) for w, c, g in gridded(half) if smallest(g, target(half))]
            == [(101, 1)], "only half-integral point")

    counts = {}
    panel = []
    for n in range(2, 11):
        records = []
        for length in range(n//2+1):
            for chosen in combinations(range((n+1)//2, n), length):
                records.append(verify(build(n, chosen), chosen))
        require(len(records) == 2**(n//2), "number of subsets")
        counts[n] = summary(records)
        panel.extend(records)
    table["constructed"] = counts
    shifted = [verify(shift(example, v, v)) for v in product((-1, 1), repeat=6)]
    table["boundary_panel"] = summary(shifted)
    compact = []
    for v in product((3, 5), repeat=6):
        a = tuple(30 + sum(v[:i]) for i in range(4))
        b = tuple(29 + sum(v[3:3+i]) for i in range(4))
        compact.append(verify(Case(a, b, (2, 3, 4, 5, 6), (15, 20))))
    table["short_spacing"] = summary(compact)
    table["three_panels"] = summary(panel + shifted + compact)
    return table


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
