"""Optional re-extraction of the left microphone times modulo two samples."""
import csv
from fractions import Fraction as F
from pathlib import Path
import sys, hashlib, json

def extract(file):
    if hashlib.sha256(file.read_bytes()).hexdigest() != "f1c3a6b9ea46914857ef77cc4f3953582071d67ab0a29adcb499287d35b010ce":
        raise ValueError("Unexpected annotation file")
    lab = ("direct","ceiling","floor","west","south","east","north")
    with file.open(encoding="utf-8") as f:
        a = {(int(F(z["mic"])),int(F(z["src"]))):[48000*F(z[x]) for x in lab] for z in csv.DictReader(f)}
    ids = [(i,j) for i in range(30) if i%5 < 4 for j in range(4)]
    lags = [[str(y-x) for x,y in zip(a[i,j],a[i+1,j])] for i,j in ids]
    if lags != json.loads((Path(__file__).resolve().parent.parent/"robust-shifts"/"differences.json").read_text()):
        raise ValueError("Relative lag mismatch")
    return [[str(x%2) for x in a[i,j]] for i,j in ids]

if __name__=="__main__":
    print(json.dumps(extract(Path(sys.argv[1])),indent=1))
