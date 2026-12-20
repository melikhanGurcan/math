"""Optional extraction of alignment cells. Python standard library only."""
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile
import argparse
import hashlib
import json
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent


def require(ok):
    if not ok:
        raise ValueError("invalid meeting or word times")


def marks(z, name):
    ids = [f for f in z.namelist()
           if f.startswith("words/" + name + ".") and f.endswith(".words.xml")]
    require(len(set(ids)) == len(ids) == 4)
    result = []
    for file in ids:
        track = []
        for w in ET.fromstring(z.read(file)).findall("w"):
            if w.get("punc") == "true" or not w.get("starttime") or not w.get("endtime"):
                continue
            a, b = (1000 * Fraction(w.get(k)) for k in ("starttime", "endtime"))
            if b <= a:
                continue
            require(a.denominator == b.denominator == 1)
            track.append((int(a), int(b)))
        require(len(track) > 0)
        result.append(track)
    return result


def groups(tracks, n, d):
    # Retained midpoint j has timestamp 2050 + 100*j + d milliseconds.
    def lo(t):
        return max(0, min(10*n, -((2050 + d - t) // 100)))

    counts = [0] * (10*n)
    for intervals in tracks:
        active = set()
        for a, b in intervals:
            active.update(range(lo(a), lo(b)))
        for i in active:
            counts[i] += 1
    for i in range(0, len(counts), 10):
        row = counts[i:i+10]
        if sum(x > 1 for x in row) >= 2:
            yield "O"
        elif row.count(1) >= 5 and max(row) <= 1:
            yield "S"
        else:
            yield "X"


def sweep(tracks, n):
    # Include every candidate boundary, even those with no class changes.
    residues = sorted({(t-2050) % 100 for track in tracks for pair in track for t in pair})
    points = sorted({-500, 500} | {i for i in range(-500, 501) if i % 100 in residues})
    changes = {}
    initial = "".join(groups(tracks, n, points[0]))
    prev = initial
    for d in points[1:]:
        now = "".join(groups(tracks, n, d))
        changes[str(d)] = [[i, x] for i, x in enumerate(now) if x != prev[i]]
        prev = now
    return dict(residues=residues, first=initial, changes=changes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manual", type=Path)
    manual = parser.parse_args().manual
    target = json.loads((HERE / "sha256.json").read_text())["manual.zip"]
    with manual.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == target)
    records = json.loads((HERE / "features.json").read_text())
    with ZipFile(manual) as archive:
        cells = {m: sweep(marks(archive, m), rec["seconds"]) for m, rec in records.items()}
    print(json.dumps(cells, sort_keys=True, separators=(",", ":")))
