"""Reduce pinned AMI meeting channels and manual time marks to pooled span counts.

Only the optional extraction needs NumPy. No transcript text or audio is emitted.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import wave
import xml.etree.ElementTree as ET
from zipfile import ZipFile

import numpy as np


DIGESTS = {
    "ES2002a.Array1-01.wav": "38887e3bf7b597fe348f3818e9fc9844d7a1e15382aab52e5316dc3228fb6c1d",
    "ES2002a.Array1-02.wav": "f6f44ca9f4632e20747b958819b2480bf50b0afe812566b5be2ec349c5a9427f",
    "ES2002a.Array1-05.wav": "8f8f5c67adf2295faedbd2a6af24ee7cafead37792eee502bebd7ab0b0ff1f98",
    "ES2005a.Array1-01.wav": "59a785d1a0e5df2e878a6c4b05fd539f06b243b2ff345465387a65cd300b7279",
    "ES2005a.Array1-02.wav": "fbdb7bcdb2938b6dfe5ef66d9263665bdcceb854e40e265da3e4ea13524f9f58",
    "ES2005a.Array1-05.wav": "c62043ea78e5ca79077594a7533cdc14511761073dc9059eaaee62f4eca0f338",
    "IS1000a.Array1-01.wav": "d6d0732cba33a59397954da72ec7c5c3eeaa9f05cdf5c872aedacdc3b13ff83d",
    "IS1000a.Array1-02.wav": "ef03ce809cf15425f8006ecee0045741f6770c0f9a8eee7413b081ffff977608",
    "IS1000a.Array1-05.wav": "67e9b5f1100effd5acfcff4cd052560d0152cd65b572462f8f676327cc803312",
    "manual.zip": "b56e5babb2496b8795deeeda7e71178d7fbc9963f94276cf2a3f4b56ebbc9f9d",
}
MEETINGS = ("ES2002a", "ES2005a", "IS1000a")
CHANNELS = ("01", "05", "02")
RATE = 16000
WIDTH = RATE // 10
RANGE = 10
GROUPS = ("solo", "overlap", "other")


def require(value, message):
    if not value:
        raise ValueError(message)


def marked_words(source, meeting, seconds):
    # For subframe j the midpoint is (2j+1)/20 seconds.
    # Half-open [a,b) contains this point iff ceil(10a-1/2) <= j < ceil(10b-1/2).
    def bound(time):
        return math.ceil(10 * Fraction(time) - Fraction(1, 2))

    counts = [0] * (10 * seconds)
    members = [name for name in source.namelist()
               if name.startswith("words/" + meeting + ".") and name.endswith(".words.xml")]
    require(len(members) == len(set(members)) == 4, "word-track count")
    for name in members:
        active = set()
        root = ET.fromstring(source.read(name))
        for word in root.findall("w"):
            if word.get("punc") == "true":
                continue
            lo = max(0, bound(word.attrib["starttime"]))
            hi = min(len(counts), bound(word.attrib["endtime"]))
            active.update(range(lo, hi))
        for index in active:
            counts[index] += 1
    groups = []
    for offset in range(0, len(counts), 10):
        part = counts[offset:offset + 10]
        if sum(x >= 2 for x in part) >= 2:
            groups.append("overlap")
        elif max(part) <= 1 and part.count(1) >= 5:
            groups.append("solo")
        else:
            groups.append("other")
    return groups


def spans(lags):
    ordered = np.sort(lags.reshape(-1, 10), axis=1)
    full = ordered[:, 9] - ordered[:, 0]
    trimmed = np.min(ordered[:, 7:] - ordered[:, :3], axis=1)
    return full, trimmed


def block(first, second):
    # Promote before abs (including -32768), multiplication and accumulation.
    a = np.frombuffer(first, dtype="<i2").reshape(-1, WIDTH).astype(np.int64)
    b = np.frombuffer(second, dtype="<i2").reshape(-1, WIDTH).astype(np.int64)
    peak = np.argmax(np.abs(b), axis=1) - np.argmax(np.abs(a), axis=1)
    # Identical 1580-sample support at each lag. Absolute dot product <= 1580 * 2**30.
    x = a[:, RANGE:WIDTH - RANGE]
    scores = [np.einsum("ij,ij->i", x, b[:, RANGE + d:WIDTH - RANGE + d])
              for d in range(-RANGE, RANGE + 1)]
    lag = np.argmax(np.stack(scores, axis=1), axis=1) - RANGE
    return zip(*spans(peak), *spans(lag), strict=True)


def pair_features(left, right, groups):
    counters = {g: Counter() for g in GROUPS}
    left.rewind()
    right.rewind()
    for start in range(0, len(groups), 32):
        subset = groups[start:start + 32]
        n = RATE * len(subset)
        rows = block(left.readframes(n), right.readframes(n))
        for group, row in zip(subset, rows, strict=True):
            counters[group][tuple(map(int, row))] += 1
    return {g: [[*v, n] for v, n in sorted(counter.items())]
            for g, counter in counters.items()}


def extract(folder):
    for name, expected in DIGESTS.items():
        with (folder / name).open("rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == expected, name)
    data = {}
    with ZipFile(folder / "manual.zip") as source:
        for meeting in MEETINGS:
            def channel(k):
                return wave.open(str(folder / f"{meeting}.Array1-{k}.wav"), "rb")

            pairs = {}
            with channel(CHANNELS[0]) as base:
                require(base.getnchannels() == 1 and base.getsampwidth() == 2 and
                        base.getframerate() == RATE and base.getcomptype() == "NONE", "PCM")
                seconds = base.getnframes() // RATE
                groups = marked_words(source, meeting, seconds)
                for suffix in CHANNELS[1:]:
                    with channel(suffix) as other:
                        require(base.getparams() == other.getparams(), "channel mismatch")
                        pairs["01-" + suffix] = pair_features(base, other, groups)
            data[meeting] = dict(seconds=seconds, pairs=pairs)
    return {"meetings": data}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    print(json.dumps(extract(args.folder), sort_keys=True, separators=(",", ":")))
