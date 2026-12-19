"""Two exact searches for one dropped path and one spurious window per receiver.
Budgets are independent. Bits 0, 1 allow drops. Bits 2, 3 allow spurious windows.
The graph calculation allows larger budgets and uses neither acoustic search.
"""
from dataclasses import dataclass
from itertools import combinations, product
from collections import Counter
import json


def require(condition, label):
    if not condition:
        raise ValueError(label)


@dataclass(frozen=True)
class Record:
    left: tuple
    right: tuple
    sites: tuple
    wall: tuple
    clock: tuple
    radius: int
    separation: int

    def validate(self):
        require(self.radius > 0 and self.separation > 0, "scale")
        require(self.clock[0] <= self.clock[1] and self.wall[0] <= self.wall[1], "box")
        require(len(set(self.sites)) == len(self.sites), "distinct sites")
        require(all(x > self.separation and 2*x+2*self.radius < self.wall[0]
                    for x in self.sites), "positive delay between separate arrivals")
        for seq in (self.left, self.right):
            require(all(x+2*self.radius < y for x, y in zip(seq, seq[1:])), "windows")


def six(a=(0,)*6, b=(0,)*6, scale=1, delete=(), extra=()):
    times = (500, 524, 596, 740, 788, 908)
    def moved(offset, changes):
        return tuple(sorted(tuple((t-offset)*scale+changes[i] for i, t in enumerate(times)
                                  if i not in delete) +
                            tuple((t-offset)*scale for t in extra)))
    sites = (198, 138, 150, 202, 166, 94, 70, 10)
    return Record(moved(0, a), moved(1, b), tuple(x*scale for x in sites),
                  (418*scale, 430*scale), (-2*scale, 2*scale), scale, scale)


def grid(pair):
    return range(2*pair[0], 2*pair[1]+1)


def events(r, c):
    # One retained path at either or both receivers. The time coordinate
    # is twice the arrival time at the first receiver, even when unobserved.
    p = 2*r.radius
    left = [(2*t, 1 << i) for i, t in enumerate(r.left)]
    right = [(2*(t+r.separation)-c, 1 << (i+len(r.left)))
             for i, t in enumerate(r.right)]
    for a, m in left:
        yield 2, m, a-p, a+p
    for b, q in right:
        yield 1, q, b-p, b+p
    for a, m in left:
        for b, q in right:
            low, high = max(a,b)-p, min(a,b)+p
            if low <= high:
                yield 0, m | q, low, high


def sweep(r):
    """Index by (2W,2c), site, drop expenditure and occupied labels."""
    for c in grid(r.clock):
        windows = list(events(r, c))
        both = {(3, m) for d, m, _, _ in windows if d == 0}
        # Dropping both copies of the echo or of the direct path gives
        # the same masks. No constraint on the delay remains in either case.
        slots = {w: [both.copy() for _ in r.sites] for w in grid(r.wall)}
        for d, m, lo, hi in windows:
            for e, q, a, b in windows:
                if d & e or m & q:
                    continue
                # Echo delay W-2x must belong to [a-hi,b-lo] in doubled units.
                for i, x in enumerate(r.sites):
                    first = max(2*r.wall[0], 4*x+a-hi)
                    last = min(2*r.wall[1], 4*x+b-lo)
                    for w in range(first, last+1):
                        slots[w][i].add((d | e, m | q))
        for w, lists in slots.items():
            yield (w, c), tuple(tuple(sorted(g)) for g in lists)


def fixed_choices(group):
    """Freeze the costly sites. At most one site per spent bit."""
    yield 0, ()
    by = {1: [], 2: [], 3: []}
    for i, options in enumerate(group):
        for cost, m in options:
            if cost:
                by[cost].append((i, m))
                yield cost, ((i, m),)
    for u in by[1]:
        for v in by[2]:
            if u[0] != v[0]:
                yield 3, (u, v)


def split(groups, seed):
    selected = {i for i, m in seed}
    for i, g in enumerate(groups):
        if i not in selected:
            labels = tuple(m for d, m in g if not d)
            if labels:
                yield i, labels


def join(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def deficits(r, mask):
    n = len(r.left)
    return n - (mask & ((1 << n)-1)).bit_count(), len(r.right) - (mask >> n).bit_count()


def missing(r, mask):
    a, b = deficits(r, mask)
    return 4*a+8*b if max(a, b) <= 1 else 16


def interval(a, b):
    return set(range(a, b+1))


def evaluate(r, seed, full):
    """Shortest covers versus the full Cartesian product, for four false budgets."""
    initial = join(m for i, m in seed)
    outside = initial | join(m for _, g in full for m in g)
    bound = missing(r, outside)
    n = len(seed)
    top = n+len(full)
    a, b = deficits(r, initial)
    best = {initial: seed}
    for i, options in full:
        new = best.copy()
        for m in options:
            for old, path in best.items():
                union = m | old
                if union not in new or len(new[union]) > len(path)+1:
                    new[union] = path + ((i, m),)
        best = new
    all_sizes = set()
    for choices in product(*[(0,)+g for i, g in full]):
        mask = initial | join(choices)
        all_sizes.add((missing(r, mask), top-choices.count(0)))
    for f in (0, 4, 8, 12):
        lower = n + max(0, (a - ((f>>2)&1) + 1)//2, (b - (f>>3) + 1)//2)
        envelope = interval(lower, top) if bound & ~f == 0 else set()
        path = min((p for m, p in best.items() if missing(r,m) & ~f == 0),
                   key=len, default=None)
        answer = set()
        if path is not None:
            used = {i for i, _ in path}
            extras = tuple((i, g[0]) for i, g in full if i not in used)
            answer = interval(len(path), top)
        require(answer == {size for required, size in all_sizes if required & ~f == 0}
                and answer <= envelope, "local interval, bound or independent product")
        yield f, envelope, answer, (path, extras) if path is not None else None


def site_witness(r, x, w, c, m):
    """Direct check by testing every possible lower endpoint for this pulse."""
    shifts = (2*x, w-2*x, 2*x-2*r.separation+c, w-2*x-2*r.separation+c)
    times = r.left + r.right
    n = len(r.left)
    options = [[(j, 2*times[j]-s) for j in range(len(times))
                if (j >= n) == (i >= 2) and m & (1 << j)] + [(None, None)]
               for i, s in enumerate(shifts)]
    for pick in product(*options):
        js = [j for j, _ in pick if j is not None]
        if len(js) != len(set(js)) or sum(1 << j for j in js) != m:
            continue
        e = max(t for _, t in pick if t is not None) - 2*r.radius
        if all(j is None or abs(e+s-2*times[j]) <= 2*r.radius
               for s, (j, _) in zip(shifts, pick)):
            return [x, e, [j for j, t in pick]]
    raise ValueError("no pulse witness")


def witness(r, key, choice, budget):
    w, c = key
    require(len({i for i, _ in choice}) == len(choice), "repeated pulse")
    pulses = [site_witness(r, r.sites[i], w, c, m) for i, m in choice]
    for y in range(2):
        drops = sum(labels[2*y:2*y+2].count(None) for x, e, labels in pulses)
        require(drops <= ((budget >> y) & 1), "drop budget")
    require(missing(r, join(m for i,m in choice)) & ~budget == 0, "false budget")
    return dict(twice_W=w, twice_c=c, pulses=pulses)


def prefix(records, exact):
    remaining = Counter(k for bound, _ in records for k in bound)
    known = set()
    index = None
    previous = set(remaining)
    for i in range(len(records)+1):
        if i:
            bound, answer = records[i-1]
            remaining.subtract(bound)
            known.update(answer)
        upper = known | {k for k,v in remaining.items() if v}
        require(known <= exact <= upper <= previous, "prefix enclosure")
        if known == upper and index is None:
            require(known == exact, "stopping rule")
            index = i
        previous = upper
    require(known == exact and index is not None, "complete")
    return dict(branches=len(records), first_closure=index)


def count(r):
    r.validate()
    signatures = {}
    for key, groups in sweep(r):
        signatures.setdefault(groups, key)
    records = [[] for _ in range(16)]
    proof = [{} for _ in range(16)]
    seen = set()
    for groups, key in signatures.items():
        for d, seed in fixed_choices(groups):
            full = list(split(groups, seed))
            # The frozen choice contributes only a fixed occupancy, cost and
            # size. Permutations of the other sites preserve count sets.
            branch = d, len(seed), join(m for i,m in seed), tuple(sorted(g for i,g in full))
            if branch in seen:
                continue
            seen.add(branch)
            for f, envelope, answer, choices in evaluate(r, seed, full):
                if not envelope:
                    continue
                for allowed in range(4):
                    if d & ~allowed:
                        continue
                    code = allowed | f
                    records[code].append((envelope, answer))
                    for k in answer - proof[code].keys():
                        path, extras = choices
                        proof[code][k] = witness(r, key, path + extras[:k-len(path)], code)
    independent, leaves = continuous(r)
    outputs = []
    for code in range(16):
        require(set(proof[code]) == independent[code], "grid versus continuous")
        outputs.append(prefix(records[code], independent[code]))
    return dict(counts=[sorted(p) for p in proof], checks=outputs,
                signatures=len(signatures), classes=len(seen), leaves=leaves, witnesses=proof)


def candidates(centres):
    """Labels at a single receiver with either no drop or exactly one drop."""
    labels = range(len(centres))
    yield from combinations(labels, 2)
    for i in labels:
        yield i, None
        yield None, i


def region(r):
    a, b = r.wall
    u, v = r.clock
    return a,b,u,v,a+u,b+v,u-b,v-a


def strips(r, x, indices, separate_emissions):
    # Project the emission intervals by comparing all pairs. The four
    # coordinates here are W, c, W+c and c-W in the original units.
    ref = (-x, x, r.separation-x, r.separation+x)
    p = [(r.left if i < 2 else r.right)[j]+ref[i] if j is not None else None
         for i, j in enumerate(indices)]
    s = list(region(r))
    for i, j, t in ((0,1,0),(2,3,0),(0,2,2),(1,3,2),(0,3,4),(1,2,6)):
        if p[i] is None or p[j] is None or (separate_emissions and t != 0):
            continue
        diff = p[j]-p[i]
        s[t] = max(s[t], diff-2*r.radius)
        s[t+1] = min(s[t+1], diff+2*r.radius)
        if s[t] > s[t+1]:
            return None
    return tuple(s)


def project(s, keep_clock=False):
    a,b,u,v,l,h,p,q = s
    if keep_clock:
        return max(2*u, 2*(a+p), 2*(l-b), l+p), min(2*v, 2*(b+q), 2*(h-a), h+q)
    return max(2*a, 2*(l-v), 2*(u-q), l-q), min(2*b, 2*(h-u), 2*(v-p), h-p)


def valid(s):
    if any(i > j for i, j in zip(s[::2], s[1::2])):
        return False
    if len(s) == 2:
        return True
    low, high = project(s)
    return low <= high


def intersection(s, t):
    return tuple((max if i % 2 == 0 else min)(a,b) for i, (a, b) in enumerate(zip(s,t)))


def continuous(r, free=""):
    """Optional sites, explicit label assignments and exact continuous feasibility."""
    options = []
    for x in r.sites:
        group = []
        for a, b in product(candidates(r.left), candidates(r.right)):
            s = strips(r, x, a+b, free == "emission")
            if s is None or not valid(s):
                continue
            if free == "wall":
                s = project(s, keep_clock=True)
            if free == "clock":
                s = project(s)
            take = frozenset((i//2,j) for i,j in enumerate(a+b) if j is not None)
            group.append((a.count(None), b.count(None), take, s))
        options.append(group)

    observed = frozenset((i, j) for i, seq in enumerate((r.left, r.right))
                         for j in range(len(seq)))
    results = set()
    visited = 0

    def visit(i, n, d0, d1, covered, s):
        nonlocal visited
        if i == len(options):
            visited += 1
            absent = observed-covered
            if len(absent) <= 2:
                f0 = sum(y == 0 for y, j in absent)
                f1 = len(absent)-f0
                if max(f0,f1) <= 1:
                    results.add((n,d0,d1,f0,f1))
            return
        visit(i+1, n, d0, d1, covered, s)
        for p, q, labels, t in options[i]:
            if d0+p <= 1 and d1+q <= 1:
                current = intersection(s,t)
                if valid(current):
                    visit(i+1, n+1, d0+p, d1+q, covered | labels, current)

    start = region(r)
    if free in ("wall", "clock"):
        start = project(start, free == "wall")
    visit(0, 0, 0, 0, frozenset(), start)
    answers = [{n for n, *costs in results if
                all(cost <= ((i >> b) & 1) for b, cost in enumerate(costs))}
               for i in range(16)]
    return answers, visited


def forecast(n, graphs, dropped, spurious, remote=0):
    # Group entries contain edge count, matching number and number of incident labels.
    total = sum(m for m, nu, v in graphs)
    answers = set()
    for m, nu, v in graphs:
        h = max(0, n+remote-v-spurious)
        if h > dropped:
            continue
        need = max(0, n+remote-spurious-h)
        low = h+max((need+1)//2, need-nu)
        answers.update(interval(low, min(total, m+dropped)))
    return answers


def forecasts(n, graphs, remote=0):
    return [sorted(forecast(n, graphs, int((code & 3) == 3),
                            int((code & 12) == 12), remote))
            for code in range(16)]


def graphs(n):
    edges = list(combinations(range(n), 2))
    for m in range(len(edges)+1):
        yield from combinations(edges, m)


def capacities(g):
    return [max(len({i for pair in sub for i in pair})
                for sub in combinations(g,k)) for k in range(len(g)+1)]


def matching(caps):
    return max(k for k, v in enumerate(caps) if v == 2*k)


def check_graphs():
    totals = {}
    for n in range(2,6):
        number = tested = subsets = 0
        for g in graphs(n):
            number += 1
            m = len(g)
            caps = capacities(g)
            subsets += 2**m
            nu = matching(caps)
            require(caps == [min(caps[-1], 2*k, k+nu) for k in range(m+1)], "matching")
            for remote in range(3):
                for dropped in range(n+1):
                    # A single group. Every unused site can be a singleton.
                    possibilities = [(k+h, v+h) for k, v in enumerate(caps)
                                     for h in range(min(dropped, m-k)+1)]
                    for spurious in range(n+remote+1):
                        feasible = {k for k, size in possibilities
                                    if size+spurious >= n+remote}
                        require(feasible == forecast(n, [(m,nu,caps[-1])], dropped,
                                                     spurious, remote), "budgets")
                        tested += 1
        totals[n] = dict(graphs=number, subsets=subsets, budgets=tested)
    return totals


def two_groups(g):
    times = (500,524,596,740)
    pair = ((0,1),(2,3))
    sites = tuple((w - times[j] + times[i])//2
                  for w, edges in ((252, g),(260,pair)) for i,j in edges)
    return Record(times,tuple(t-1 for t in times),sites,(250,262),(-2,2),1,1)


def label(counts):
    return ",".join(map(str, counts)) or "empty"


def summary(records):
    checks = [x for r in records for x in r["checks"]]
    return dict(inputs=len(records), budget_cases=len(checks),
                signatures=sum(r["signatures"] for r in records),
                continuous_assignments=sum(r["leaves"] for r in records),
                branch_classes=sum(r["classes"] for r in records),
                zero_pending=sum(x["branches"] == 0 for x in checks),
                pending=sum(x["branches"] for x in checks),
                prefixes=sum(1+x["branches"] for x in checks),
                early=sum(x["first_closure"] < x["branches"] for x in checks),
                first_closure_sum=sum(x["first_closure"] for x in checks),
                outcomes={i:dict(Counter(label(r["counts"][i]) for r in records))
                          for i in range(16)})


def relax(r, original):
    out = {}
    for free in ("wall", "clock", "emission"):
        relaxed, _ = continuous(r, free)
        require(all(set(old) <= new for old,new in zip(original, relaxed)), "relaxation")
        added = [sorted(new-set(old)) for old,new in zip(original, relaxed)]
        out[free] = dict(extra_by_budget=added, budget_cases_changed=sum(map(bool,added)),
                         extra_count_decisions=sum(map(len,added)))
    return out


def main():
    table = {"graphs": check_graphs()}
    pair = [(3,3,6),(5,1,6)]
    profile = dict(nominal=six(), remote=six(extra=(1400,)), deleted=six(delete=(0,)),
                   split=six(b=(3,3,-3,-3,3,3)), offset=six(b=(5,)*6))
    records = {name:count(r) for name,r in profile.items()}
    require(records["nominal"]["counts"] == forecasts(6,pair), "six windows")
    require(records["remote"]["counts"] == forecasts(6,pair,1), "seven windows")
    table["profiles"] = {name:dict(counts=data["counts"], checks=data["checks"],
                                    witnesses={i:data["witnesses"][i] for i in (0,3,12,15)})
                         for name,data in records.items()}
    table["relaxations"] = {k:relax(profile[k],records[k]["counts"])
                             for k in ("nominal","split","offset")}
    table["profile_summary"] = summary(list(records.values()))
    four = []
    for g in graphs(4):
        r = count(two_groups(g))
        require(r["counts"] == forecasts(4,[(len(g),matching(capacities(g)),capacities(g)[-1]),(2,2,4)]),
                "physical graph pair")
        four.append(r)
    table["four"] = summary(four)

    inside = []
    for bits in range(12):
        a = tuple(1 if (i+bits) % 12 < 6 else -1 for i in range(12))
        r = count(six(a[:6],a[6:],scale=2))
        require(r["counts"] == forecasts(6,pair), "interior perturbation")
        inside.append(r)
    table["interior"] = summary(inside)
    boundary = [count(six(v,v)) for v in product((-1,1), repeat=6)]
    table["boundary"] = summary(boundary)
    table["total"] = summary(list(records.values()) + four + inside + boundary)
    return table


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
