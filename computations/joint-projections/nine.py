"""Untrimmed layers, shortest witnesses and the reverse comparison at cap three."""
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
left = runpy.run_path(str(HERE / "growth.py"))
right = runpy.run_path(str(HERE / "reverse.py"))
CAP = 3
LIMIT = 2 << CAP
LAST = 3 * CAP


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def forward(absent):
    """One lexicographically first prefix per record. Keep every record."""
    rows = {left["init"](absent): ()}
    sizes, layers, first = [], [], {}
    for n in range(1, LAST + 1):
        following = {}
        for row, prefix in rows.items():
            for d, child in enumerate(left["successors"](row)):
                following.setdefault(child, prefix + (d,))
        rows = following
        sizes.append(len(rows))
        layer = set()
        for row, word in rows.items():
            p, q = left["output"](row)
            if q < LIMIT:
                require((p | q) == p, "minimal subset")
                layer.add((p, q))
                first.setdefault((p, q), word)
        layers.append(layer)
    # Check each new key by constructing visible supports and testing inclusion.
    direct = right["direct"] if absent else left["ref"]["direct"]
    for key, word in first.items():
        require(direct(word) == key, ("visible", absent, word))
        require(key in layers[len(word)-1], "witness length")
        require(all(key not in layer for layer in layers[:len(word)-1]), "shortest")
    return sizes, layers, first


def backward(layers):
    """Compare the actual absent-start mask sets at each depth without pruning."""
    rows = {right["START"]}
    sizes = []
    for expected in layers:
        rows = {child for row in rows for child in right["steps"](row)}
        sizes.append(len(rows))
        require({(x[3], x[10]) for x in rows if x[10] < LIMIT} == expected,
                "untrimmed reverse masks")
    summary, persistent = right["run"](CAP)
    require(set(persistent) == layers[-1], "reduced reverse masks")
    require([n for _, n in summary["layers"]] == list(map(len, layers)), "reverse counts")
    return sizes, summary


def digits(word):
    return "".join(map(str, word))


def main():
    sa, a, free = forward(False)
    sb, b, absent = forward(True)
    sr, reverse = backward(b)
    require(list(map(len, a)) == [1, 4, 7, 14, 20, 24, 34, 35, 36], "free counts")
    require(list(map(len, b)) == [2, 5, 11, 16, 23, 29, 34, 35, 36], "absent counts")
    short = a[0] | a[1]
    stable = a[-1]
    require(short == {(1, 1), (3, 3), (7, 3), (7, 7)}, "short keys")
    require(a[0] < a[1] and short.isdisjoint(stable), "short layers")
    require(all(x < y for x, y in zip(a[2:], a[3:])), "nested free layers")
    require(all(x < y for x, y in zip(b, b[1:])), "nested absent layers")
    require(a[6:] == b[6:], "common layers")
    require(free.keys() == short | stable and absent.keys() == stable, "catalogues")
    require(len(stable) == reverse["persistent"] and len(free) == reverse["total"], "totals")
    for n, word in ((8, "31631631"), (9, "531631631")):
        key = ((2 << n) - 2, 14)
        for layers, words in ((a, free), (b, absent)):
            require(layers[n-1] - layers[n-2] == {key}, "last arrivals")
            require(digits(words[key]) == word, "last witnesses")

    # Columns are masks P,Q and the least shortest words for the two starts.
    witnesses = [[p, q, digits(free[p, q]), digits(absent[p, q])] for p, q in sorted(stable)]
    transient = [[p, q, digits(free[p, q])] for p, q in sorted(short)]
    print(json.dumps(dict(cap=CAP, free_rows=sa, absent_rows=sb, reverse_rows=sr,
                          free_counts=list(map(len, a)), absent_counts=list(map(len, b)),
                          reduced_reverse_digest=reverse["pairs_digest"],
                          persistent=len(stable), total=len(free),
                          direct_witnesses=len(free) + len(absent),
                          transient=transient, witnesses=witnesses), indent=2))


if __name__ == "__main__":
    main()
