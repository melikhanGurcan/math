"""Boundary caps: compare the actual integer pairs, their onset and witnesses."""
from itertools import product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
left = runpy.run_path(str(HERE / "growth.py"))
right = runpy.run_path(str(HERE / "reverse.py"))
visible = runpy.run_path(str(HERE / "check.py"))["direct"]


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def digits(word):
    return "".join(str(d) for d in word)


def advance(fixed):
    """All layers of untrimmed forward records with one prefix per row."""
    rows = {left["init"](fixed): ()}
    sizes = []
    layers = []
    for _ in range(6):
        following = {}
        for row, word in rows.items():
            for d, z in enumerate(left["successors"](row)):
                following.setdefault(z, word + (d,))
        rows = following
        sizes.append(len(rows))
        outputs = {}
        for row, word in rows.items():
            outputs.setdefault(left["output"](row), word)
        layers.append(outputs)
    return layers, sizes


def masks(k, values):
    return {(p, q) for p, q in values if q < (2 << k)}


def confirm(cap, all_layers, fixed_layers, totals):
    length = 3*max(1, cap)
    summary, keys = right["run"](cap)
    stable = masks(cap, all_layers[length-1])
    require(stable == set(keys) == masks(cap, fixed_layers[length-1]), "directions")
    require(len(stable) == len(keys) == summary["persistent"], "duplicate pair")
    short = masks(cap, all_layers[0].keys() | all_layers[1].keys())
    require(all(p & 1 for p, _ in short), "short support")
    require(not short & stable, "separation")
    expected = tuple(masks(cap, layer) for layer in all_layers)
    require(set.union(*expected) == short | stable, "all lengths")
    require(all(group == stable for group in expected[length-1:]), "onset")
    require(expected[length-2] != stable, "earlier onset")
    require(len(short | stable) == summary["total"] == totals[cap], "correction")
    witnesses = []
    for key in sorted(stable):
        first = next(i for i, layer in enumerate(expected, 1) if key in layer)
        free = all_layers[first-1][key]
        fixed = fixed_layers[length-1][key]
        require(visible(free) == key, "free witness")
        require(right["direct"](fixed) == key, "absent witness")
        witnesses.append([*key, digits(free), digits(fixed)])
    for key in short:
        require(visible(all_layers[1][key]) == key, "short witness")
    return dict(k=cap, onset=length, distinct=[len(layer) for layer in expected],
                reverse_rows=summary["layers"][-1][0], persistent=len(stable),
                transient=sorted(short), total=summary["total"], witnesses=witnesses)


def main():
    free, sa = advance(False)
    fixed, sb = advance(True)
    # Compare supports directly at every word through length three.
    reviews = 0
    for n in range(1, 4):
        for word in product(range(7), repeat=n):
            for bit, direct in ((False, visible), (True, right["direct"])):
                row = left["init"](bit)
                for d in word:
                    row = tuple(left["successors"](row))[d]
                require(left["output"](row) == direct(word), "word")
                reviews += 1
    results = [confirm(k, free, fixed, (2, 7, 16)) for k in range(3)]
    rejected = 0
    for k in (-1, False, 1.5):
        try:
            right["run"](k)
        except ArithmeticError as exc:
            require(str(exc) == "nonnegative integer cap", "unexpected rejection")
            rejected += 1
    require(rejected == 3, "input checks")
    print(json.dumps(dict(free=sa, absent=sb, direct=reviews, cases=results,
                          rejected_inputs=rejected), indent=2))


if __name__ == "__main__":
    main()
