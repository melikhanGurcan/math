"""Reduce public AMI channels and word times to labels and paired scores.

Optional. Requires NumPy in addition to Python 3.11+. Audio, word text and
individual track identifiers are omitted from the output.
"""
import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import wave
import xml.etree.ElementTree as ET
from zipfile import ZipFile

import numpy as np

HERE = Path(__file__).resolve().parent
SHIFTS = (-20, -10, -5, -2, -1, 0, 1, 2, 5, 10, 20)
RATE = 16_000
WIDTH = RATE // 10


def require(ok, name):
    if not ok:
        raise ValueError(name)


def digest(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def annotations(source, name, seconds):
    def bound(t):
        # [start, end) intersected with the grid (2*j+1)/20.
        return math.ceil(10 * Fraction(t) - Fraction(1, 2))

    missing = 0
    members = [x for x in source.namelist()
               if x.startswith("words/" + name + ".") and x.endswith(".words.xml")]
    require(len(set(members)) == len(members) == 4, "track inventory")
    counts = [0] * (seconds * 10)
    for member in members:
        active = set()
        timed = 0
        for w in ET.fromstring(source.read(member)).findall("w"):
            if w.get("punc") == "true":
                continue
            a, b = w.get("starttime"), w.get("endtime")
            if not a or not b or Fraction(b) <= Fraction(a):
                missing += 1
                continue
            timed += 1
            active.update(range(max(0, bound(a)), min(len(counts), bound(b))))
        require(timed, "empty track")
        for j in active:
            counts[j] += 1

    def group(j):
        frame = counts[j:j+10]
        if sum(x >= 2 for x in frame) >= 2:
            return "O"
        if max(frame) <= 1 and frame.count(1) >= 5:
            return "S"
        return "X"

    return {str(d): "".join(group(10*i+d) for i in range(2, seconds-2))
            for d in SHIFTS}, missing


def samples(channel, n):
    raw = np.frombuffer(channel.readframes(n * RATE), dtype="<i2")
    require(len(raw) == n * RATE, "truncated PCM")
    return raw.reshape(-1, WIDTH).astype(np.int64)


def passes(a, b):
    # Products and sums are signed 64-bit integers. Magnitude <= 1580 * 2**30.
    x = a[:, 10:-10]
    y = [b[:, 10+d:1590+d] for d in range(-10, 11)]
    dot = np.stack([np.einsum("ij,ij->i", x, block) for block in y], axis=1)
    shifts = np.argmax(dot, axis=1) - 10
    s = np.sort(shifts.reshape(-1, 10), axis=1)
    return {str(q): (np.min(s[:, q-1:] - s[:, :11-q], axis=1) <= 8).astype(int)
            for q in (10, 8)}


def reduce_one(name, folder, source):
    def channel(k):
        return wave.open(str(folder / f"{name}.Array1-{k}.wav"), "rb")

    with channel("01") as a, channel("02") as b, channel("05") as c:
        require(a.getparams() == b.getparams() == c.getparams(), "channel mismatch")
        require((a.getnchannels(), a.getsampwidth(), a.getframerate(), a.getcomptype())
                == (1, 2, RATE, "NONE"), "audio format")
        total = a.getnframes() // RATE
        require(total > 4, "too short")
        for f in (a, b, c):
            f.setpos(f.getnframes() - 1)
            require(len(f.readframes(1)) == 2, "truncated channel")
            f.setpos(2 * RATE)
        labels, missing = annotations(source, name, total)
        scores = {"10": "", "8": ""}
        for i in range(2, total - 2, 32):
            n = min(total - 2 - i, 32)
            x = samples(a, n)
            left, right = (passes(x, samples(f, n)) for f in (b, c))
            for k in scores:
                scores[k] += "".join("-0+"[z + 1] for z in left[k] - right[k])
        return dict(seconds=total-4, omitted=missing, labels=labels, scores=scores)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    files = json.loads((HERE / "sha256.json").read_text())
    for filename, expected in files.items():
        require(digest(args.folder / filename) == expected, filename)
    with ZipFile(args.folder / "manual.zip") as archive:
        records = {name: reduce_one(name, args.folder, archive)
                   for name in sorted({f.split(".")[0] for f in files if f.endswith(".wav")})}
    print(json.dumps(records, sort_keys=True, separators=(",", ":")))
