"""Exact forked clock paths and a capped two-lane replay, using equal charges."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
lib = runpy.run_path(str(ROOT / "long-solve.py"))
base = lib["edge"]["base"]
need = base["need"]
rules = ("pair", "group", "both")


def instance(m):
    need(type(m) is int and m >= 6)
    u = m*m*3**m
    b = 3**(m-3)
    v = (m-3)*3*b
    rows = [(0, 0, 0, 0), (0, 0, -u-2, 0), (0, 0, 11, 0),
            (9*b, u, 10, 9*b), (2, u, 10, 1), (6*b, u, -u-3, 3*b),
            (m*v, u, -u-1, v), (5*b, u, 1, b), (m, u, -4, 1)]
    rows += [(j*j*3**(m-j), u, -j, j*3**(m-j)) for j in range(3, m+1)]
    return rows, u


def compact():
    return [(0, 0, 0, 0), (0, 0, -91, 0), (0, 0, 43, 0),
            (4, 30, 39, 4), (2, 30, 39, 1), (2, 30, -94, 1),
            (5, 30, 7, 1), (6, 30, -90, 1), (3, 30, -7, 1), (24, 30, -90, 6)], 30


def audit(rows, u, rule, expected, answer):
    """Rebuild each failure by direct enumeration, requiring a unique pivot."""
    n = len(rows)
    s = [row[2] for row in rows]
    pairs = [(i,j) for i in range(n) for j in range(n) if s[i] < s[j]]
    scan = len(pairs)+2*n
    r = Q(0)
    for i in range(n):
        for j in range(n):
            need(base["line"](rows, -u, u, ("edge", i, j))[0] <= 0)
    costs = []
    found = []

    def threshold(key):
        d, t = base["line"](rows, -u, u, key)
        need(t >= 0 and (t or d <= 0))
        return Q(d,t) if t else Q(0)

    for y in expected:
        need(type(y) is int and y > r)
        den, num = r.denominator, r.numerator
        values = [Q((rows[i][0]-rows[j][1])*den-(rows[i][3]+rows[j][3])*num,
                    den*(s[j]-s[i])) for i,j in pairs]
        x = max(values)
        need(values.count(x) == 1 and -u <= x <= u)
        p, q = pairs[values.index(x)]
        west = [threshold(("upper", i,p,q)) for i in range(n) if s[i] < s[p]]
        east = [threshold(("lower", p,q,k)) for k in range(n) if s[q] < s[k]]
        mid = s[p] if max(west, default=0) > r else s[q]
        slopes = [threshold((kind, i,j,k))
                  for j in range(n) if s[j] == mid
                  for i in range(n) if s[i] < mid
                  for k in range(n) if mid < s[k]
                  for kind in ("upper", "lower")]
        a, b = max(west+east), max(slopes)
        need(r < min(a,b) and y == (a,b,max(a,b))[rule])
        costs.append((scan, (len(west)+len(east) if rule != 1 else 0)
                      + (len(slopes) if rule != 0 else 0)))
        found.append((mid, (p,q), y))
        r = Q(y)
    base["verify"](rows, -u, u, answer)
    need(answer[:3] == (r, 0, 0))
    return found, costs + [(scan, 0)]


def lane(path, cap):
    """Run fixed scan slots, then authorize a batch only while budget remains."""
    done = 0
    for scan, tests in path:
        for _ in range(scan-1):
            yield 0, False
        if not tests:
            yield 0, True
            return
        yield 0, False
        if done == cap:
            return
        for _ in range(tests-1):
            yield 0, False
        yield 1, False
        done += 1


def race(paths, cap, budget):
    need(type(cap) is int and cap >= 0 and type(budget) is int and budget >= 0)
    runners = [lane(path, cap) for path in paths[:2]]
    paid = jumps = 0
    for t in range(2*budget):
        event = next(runners[t%2], None)
        if event is not None:
            paid += 1
            jumps += event[0]
            if event[1]:
                return [rules[t%2], t+1, paid, jumps]
    return [None, 2*budget, paid, jumps]


def check_race(paths, cap, budget):
    result = race(paths, cap, budget)
    winner, turns, paid, jumps = result
    options = [(2*sum(a+b for a,b in t)-1+i, rules[i])
               for i,t in enumerate(paths[:2]) if len(t)-1 <= cap]
    expect = min([(2*budget+1,None)] + options,key=lambda item:item[0])
    need(expect == (turns+(winner is None), winner))
    need(paid <= turns <= 2*budget and jumps <= 2*cap)
    return result


def whole(paths):
    """Alternate complete batches, checking for a fit after each jump."""
    paid = sum(path[0][0] for path in paths[:2])
    jumps = 0
    for k in range(min(len(path)-1 for path in paths[:2])):
        for j,path in enumerate(paths[:2]):
            paid += path[k][1]+path[k+1][0]
            jumps += 1
            if k+2 == len(path):
                return [rules[j], paid, jumps]
    raise ValueError("nonempty paths expected")


def case(rows, u, m):
    paths = []
    targets = [[1,m-1,m],[2,3,m],[2,4,*range(5,m+1)]]
    for i,rule in enumerate(rules):
        trace = []
        answer = lib["solve"](rule, rows, -u, u, trace)
        found, cost = audit(rows, u, i, targets[i], answer)
        need(found == [step[:3] for step in trace])
        paths.append(cost)
    work = [sum(a+b for a,b in path) for path in paths]
    need([len(p)-1 for p in paths] == [3,3,m-2])
    if m <= 12:
        need(base["eliminate"](rows, -u, u) == m)
    budget = min(work[:2])
    for cap in (0,2,3,m):
        for lim in (0, budget-1, budget, max(work[:2])):
            check_race(paths, cap, lim)
    return dict(updates=list(map(len,targets)), work=work, batches=whole(paths),
                slots=check_race(paths, 3, budget))


def drops(rows, u):
    out = []
    for i in range(len(rows)):
        rest = rows[:i]+rows[i+1:]
        counts = []
        for rule in rules:
            trace = []
            answer = lib["solve"](rule, rest, -u, u, trace)
            base["verify"](rest, -u, u, answer)
            need(answer[0] == base["eliminate"](rest, -u, u))
            counts.append(len(trace))
        need(counts[2] <= max(counts[:2]))
        out.append(counts)
    return out


def controls(rows, u):
    ans = lib["solve"]("both", rows, -u, u)
    ok = [2,4,5,6]
    cases = [(2,[2,5,6],ans), (2,[2,3,5,6],ans), (2,[2,4,5,5,6],ans),
             (2,[2,4,5],ans), (1,ok,ans), (0,ok,ans),
             (2,ok,(ans[0], Q(1), ans[2], ans[3])),
             (2,ok,(*ans[:3], ("zero",)))]
    for args in cases:
        try:
            audit(rows, u, *args)
        except ValueError:
            continue
        raise ValueError("accepted modified trace or answer")
    return len(cases)


def main(full):
    rows,u = compact()
    sizes = [*range(6,17),20,24,32,48,64] if full else [6,7,8,12,16]
    panel = {str(m):case(*instance(m),m) for m in sizes}
    return dict(order=rules, batch_fields=["winner","work","updates"],
                slot_fields=["winner","turns","work","updates"], family=panel,
                compact=case(rows,u,6), single_deletions=drops(rows,u),
                negatives=controls(rows,u))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--full", action="store_true")
    print(json.dumps(main(parser.parse_args().full), indent=2))
