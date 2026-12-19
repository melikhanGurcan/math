"""Compare the decimal annotations with lag rounding, using exact fractions."""
import csv
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
DIGEST = "f1c3a6b9ea46914857ef77cc4f3953582071d67ab0a29adcb499287d35b010ce"


def derive(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Source mismatch")
    names = ("direct","ceiling","floor","west","south","east","north")
    table = {}
    with path.open(encoding="utf8") as src:
        for row in csv.DictReader(src):
            i,j = int(F(row["mic"])),int(F(row["src"]))
            table[i,j] = tuple(F(row[k]) for k in names)
    return [[str(48000 * (t-s)) for s,t in zip(table[i,j],table[i+1,j])]
            for i in range(30) if i % 5 < 4 for j in range(4)]


def best(row, k, require):
    def span(S):
        y = [row[j] for j in S]
        return max(y) - min(y)
    return min(span(S) for S in combinations(range(7), k) if not require or 0 in S)


def results():
    lags = [[F(x) for x in row] for row in json.loads((HERE/"differences.json").read_text())]
    nearest = [[round(x) for x in row] for row in lags]
    if nearest != json.loads((HERE/"features.json").read_text())["labels"] or len(nearest)!=96:
        raise ArithmeticError("Reference lags differ")
    out = {}
    for require in [True, False]:
        counts = []
        for k in range(1,8):
            pairs = [(best(a,k,require),best(b,k,require)) for a,b in zip(lags,nearest)]
            if any(abs(x-y)>1 or (x<=8<y) for x,y in pairs):
                raise ArithmeticError("Unexpected span change")
            counts.append(dict(retained=k, original=sum(x<=8 for x,y in pairs),
                               rounded=sum(y<=8 for x,y in pairs),
                               rounded_only=[i for i,(x,y) in enumerate(pairs) if y<=8<x],
                               max_unrounded_radius=str(max(x for x,y in pairs)/4)))
        out["direct_required" if require else "any_labels"] = counts
    return out


if __name__=="__main__":
    if len(sys.argv)==1:
        print(json.dumps(results(),indent=2))
    elif len(sys.argv)==2:
        print(json.dumps(derive(Path(sys.argv[1])),indent=1))
    else:
        raise SystemExit("Pass at most one source CSV.")
