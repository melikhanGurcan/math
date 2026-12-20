"""Exact alignment contrasts and minimum contiguous label-permutation spans."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OLD = ("ES2006a", "ES2008a", "IS1004a", "IS1005a", "TS3007a", "TS3008a")
NEW = ('ES2011a',)
ROOMS = ("ES", "IS", "TS")
SHIFTS = ("-20", "-10", "-5", "-2", "-1", "0", "1", "2", "5", "10", "20")
CHECKS = {
    "plan.md": "df6fe2cf3d8b02203b48217b89f0c20b456360bcbbb8507c32344076449579d3",
    "supplement.md": "d6ceab920ca143e533a2b8f28c8a81a7acbfaa12950bb0c676041acfdcbf24f0",
}


def require(ok):
    if not ok:
        raise ValueError("bad input or discrepancy")


def tally(labels, scores):
    n, m = labels.count("O"), labels.count("S")
    z = sum(v for l, v in zip(labels, scores, strict=True) if l == "O")
    w = sum(v for l, v in zip(labels, scores, strict=True) if l == "S")
    return n, m, z, w


def capacity(row):
    pos_o, flat_o, neg_s, flat_s, _ = row
    return min(pos_o, neg_s + flat_s) + min(neg_s, pos_o + flat_o)


def shortest(labels, scores):
    n, m, z, w = tally(labels, scores)
    if n * m == 0:
        return None
    margin = m * z - n * w
    if margin <= 0:
        return 0, 0
    # A negative O or a positive S cannot contribute to a gain.
    classes = {("O", 1): 0, ("O", 0): 1, ("S", -1): 2, ("S", 0): 3}
    cats = [classes.get(pair, 4) for pair in zip(labels, scores, strict=True)]
    row = [0] * 5
    left = 0
    best = (len(labels) + 1, 0)
    for right, c in enumerate(cats):
        row[c] += 1
        while (n + m) * capacity(row) >= margin:
            best = min(best, (right - left + 1, left))
            row[cats[left]] -= 1
            left += 1
    require(best[0] <= len(labels))
    return best


def exhaustive(labels, scores):
    # Enumerate actual relabelings in lexicographic order of (length, start).
    n, m, z, w = tally(labels, scores)
    if not n or not m:
        return None
    for length in range(len(labels) + 1):
        for start in range(len(labels) - length + 1):
            span = range(start, start + length)
            sites = [i for i in span if labels[i] != "X"]
            for o in combinations(sites, sum(labels[i] == "O" for i in sites)):
                trial = list(labels)
                for i in sites:
                    trial[i] = "O" if i in o else "S"
                a, b, x, y = tally(trial, scores)
                if b * x <= a * y:
                    return length, start
    raise ArithmeticError("whole interval must suffice")


def test():
    cases = 0
    alphabet = list(product("OS", (-1, 0, 1))) + [("X", 0)]
    for size in range(1, 6):
        for samples in product(alphabet, repeat=size):
            labels, scores = zip(*samples)
            require(shortest(labels, scores) == exhaustive(labels, scores))
            cases += 1
    return cases


def average(x):
    if not x or None in x:
        return None
    return sum(x) / len(x)


def aggregate(values):
    rooms = {room: average([v for name, v in values.items() if name[:2] == room])
             for room in ROOMS}
    return dict(rooms=rooms, equal_room_mean=average(list(rooms.values())))


def run(records, names, q):
    all_rows = {}
    values = {}
    for d in (*SHIFTS, "rotation"):
        rows = {}
        for name in names:
            rec = records[name]
            size = rec["seconds"]
            if d == "rotation":
                x = rec["labels"]["0"]
                labels = x[size // 2:] + x[:size // 2]
            else:
                labels = rec["labels"][d]
            scores = ["-0+".index(s) - 1 for s in rec["scores"][q]]
            n, m, z, w = tally(labels, scores)
            delta = Q(m*z - n*w, n*m) if n*m else None
            rows[name] = dict(O=n, S=m, X=size-n-m, sum_O=z, sum_S=w,
                              contrast=delta, shortest=shortest(labels, scores))
        values[d] = {name: row["contrast"] for name, row in rows.items()}
        all_rows[d] = dict(meetings=rows, **aggregate(values[d]))
    small = [d for d in SHIFTS if abs(int(d)) <= 5]
    means = [all_rows[d]["equal_room_mean"] for d in small]

    def minimum(xs):
        return min(xs) if None not in xs else None

    individual = {name: minimum([values[d][name] for d in small]) for name in names}
    separate = aggregate(individual)
    shared = minimum(means)
    if shared is not None:
        require(separate["equal_room_mean"] <= shared)
    return dict(alignments=all_rows, shared_minimum=shared,
                separate_minima=dict(meetings=individual, **separate))


def decode(rec, table):
    residues = table["residues"]
    require(residues == sorted(set(residues)) and all(0 <= r < 100 for r in residues))
    points = sorted({-500, 500} | {i for i in range(-500, 501) if i % 100 in residues})
    changes = table["changes"]
    require(set(changes) == {str(d) for d in points[1:]})
    row = list(table["first"])
    require(len(row) == rec["seconds"] and set(row) <= set("OSX"))
    labels = {-500: table["first"]}
    for d in points[1:]:
        last = -1
        for j, x in changes[str(d)]:
            require(last < j < len(row) and x in ("O", "S", "X") and x != row[j])
            last = j
            row[j] = x
        labels[d] = "".join(row)
    for step in SHIFTS:
        t = 100 * int(step)
        if -500 <= t <= 500:
            require(labels[max(k for k in points if k <= t)] == rec["labels"][step])
    return labels


def analyze_cells(records, labels, names, q):
    # Descriptive follow-up. For a midpoint at a word boundary the new
    # value applies, so a common refinement can use the last key <= t.
    each = {}
    report = {}
    for name in names:
        x = labels[name]
        scores = ["-0+".index(s) - 1 for s in records[name]["scores"][q]]
        rows = {}
        for d, row in x.items():
            n, m, z, w = tally(row, scores)
            require(n > 0 and m > 0)
            rows[d] = (Q(m*z - n*w, m*n), shortest(row, scores))
        each[name] = {d: v[0] for d, v in rows.items()}
        first, when = min((v[0], d) for d, v in rows.items())
        length, start, at = min((*v[1], d) for d, v in rows.items())
        breaks = sorted(rows)
        bad = []
        for i, d in enumerate(breaks):
            if rows[d][0] > 0:
                continue
            stop = breaks[i + 1] if d != 500 else None
            if bad and bad[-1][1] == d:
                bad[-1][1] = stop
            else:
                bad.append([d, stop])
        report[name] = dict(cells=len(breaks), minimum=first, earliest_ms=when,
                            nonpositive=bad, minimum_block=[length, start, at])
    union = sorted({d for name in names for d in each[name]})
    curve = {t: aggregate({k: y[max(d for d in y if d <= t)] for k, y in each.items()})
             for t in union}
    separate = aggregate({name: x["minimum"] for name, x in report.items()})
    common = {}
    for room in (*ROOMS, "all"):
        def at_time(t):
            return (curve[t]["equal_room_mean"] if room == "all" else curve[t]["rooms"][room])
        if any(at_time(t) is None for t in union):
            common[room] = None
        else:
            common[room] = min((at_time(t), t) for t in union)
    if common["all"] is not None:
        require(separate["equal_room_mean"] <= common["all"][0])
    return dict(meetings=report, common_minimum=common, separate_minimum=separate)


def run_all(records):
    require(set(records) == set(NEW) | set(OLD))
    require({m[:-1] for m in NEW}.isdisjoint(
        {m[:-1] for m in (*OLD, "ES2002a", "ES2005a", "IS1000a")}))
    files = json.loads((HERE / "sha256.json").read_text())
    require(set(files) == {"manual.zip"} |
            {f"{name}.Array1-{c}.wav" for name in records for c in ("01", "02", "05")})
    require(all(len(x) == 64 and set(x) <= set("0123456789abcdef") for x in files.values()))
    for rec in records.values():
        require(set(rec) == {"seconds", "labels", "scores", "omitted"})
        require(set(rec["labels"]) == set(SHIFTS) and set(rec["scores"]) == {"8", "10"})
        require(type(rec["seconds"]) is int and rec["seconds"] > 0)
        require(type(rec["omitted"]) is int and rec["omitted"] >= 0)
        for field, alphabet in (("labels", "OSX"), ("scores", "-0+")):
            for s in rec[field].values():
                require(type(s) is str and len(s) == rec["seconds"] and set(s) <= set(alphabet))
    cells = json.loads((HERE / "cells.json").read_text())
    require(set(cells) == set(records))
    decoded = {m: decode(rec, cells[m]) for m, rec in records.items()}
    result = {"exhaustive_tests": test()}
    for key, names in (("new", NEW), ("earlier", OLD)):
        result[key] = {q: run(records, names, q) for q in ("10", "8")}
        for q in ("10", "8"):
            result[key][q]["continuous"] = analyze_cells(records, decoded, names, q)
    return result


if __name__ == "__main__":
    for filename, expected in CHECKS.items():
        require(hashlib.sha256((HERE / filename).read_bytes()).hexdigest() == expected)
    features = json.loads((HERE / "features.json").read_text())
    print(json.dumps(run_all(features), sort_keys=True, indent=2, default=str))
