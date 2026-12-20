"""Reduce pinned AMI meeting channels and manual time marks to joint pass counts.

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
    "ES2006a.Array1-01.wav": "cb01cbce9e4bbee5cfb0be7547eacc2ebafc097fccc95b46658df3c7c687b405",
    "ES2006a.Array1-02.wav": "aadfc8776cb70f156b982477cec945aeee457554f0a7bec20fa98f154110078c",
    "ES2006a.Array1-05.wav": "110e9297b1055b72cee131c10db9a8e466ca7d2eb7b27277bb8278e86610cc97",
    "ES2008a.Array1-01.wav": "2382b3b7eea81ff6393555680c660f4b00be3f0971aef2a0a71197bb5109eae1",
    "ES2008a.Array1-02.wav": "24dffd30b9d2cc6a4ca96d192d1993d6e36fe49dcc52d04191073ed4d6ccfb53",
    "ES2008a.Array1-05.wav": "4bbf75116960323722efc1e6d7d55fd4e2204ee9df72cd7441858072d6a38679",
    "IS1004a.Array1-01.wav": "94cbb0f0cadfe3d8d4d4bfd699d1e40f5a66cece979de24718721ebcc0f08f6a",
    "IS1004a.Array1-02.wav": "a2e2dca656c754700ccb7f463b56743cd1fd5f2a40f5a0f95b02af8c5577d755",
    "IS1004a.Array1-05.wav": "3f6d6e61e896c91c5f1ad90726ccc1f5283fa764156394f699750c3a18fc914a",
    "IS1005a.Array1-01.wav": "2e33dc55de7e2a72c737aee2b84ea346cc32791c41f36c3afee1d84c9a1c54a9",
    "IS1005a.Array1-02.wav": "3adac36ed148ce22c8a3bdf3c289d394ea2b9ab714f142a3d8a56d558c133b26",
    "IS1005a.Array1-05.wav": "2cc5d5715fc75d00f5f70d5693e004485e0693f64c27851877dd58d9b5d46444",
    "TS3007a.Array1-01.wav": "285141beafbedd413a5e97f818630165481d5d62fb8680d8bd9e6925e2fc5084",
    "TS3007a.Array1-02.wav": "f3a9472e1d322201eee6eb79d9666c7838255a80c65df0b2399d593d53b2c8c5",
    "TS3007a.Array1-05.wav": "e6452551b47927071bc695eb07088fce71f665af13766f3d656327d1afa2ebcf",
    "TS3008a.Array1-01.wav": "1c34217da04c9bfbd9884727f939cbde25372441720ad467c74e8a792e99ecbc",
    "TS3008a.Array1-02.wav": "b9f4f66b2823ab7ca1044e0e92ce5ad6a9dd24110086424926fd29b6f2f5e844",
    "TS3008a.Array1-05.wav": "5d1c708ae6b957abcce09bf918fbc8aec92de297de9de31ab1ba9dd3733d1b5b",
    "manual.zip": "b56e5babb2496b8795deeeda7e71178d7fbc9963f94276cf2a3f4b56ebbc9f9d",
}
MEETINGS = ('ES2006a', 'ES2008a', 'IS1004a', 'IS1005a', 'TS3007a', 'TS3008a')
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
            if not {"starttime", "endtime"} <= word.attrib.keys():
                continue  # Two unaligned entries in ES2008a have no usable interval.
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
    # Identical 1580-sample support at each lag. Absolute dot product <= 1580 * 2**30.
    x = a[:, RANGE:WIDTH - RANGE]
    scores = [np.einsum("ij,ij->i", x, b[:, RANGE + d:WIDTH - RANGE + d])
              for d in range(-RANGE, RANGE + 1)]
    lag = np.argmax(np.stack(scores, axis=1), axis=1) - RANGE
    return np.column_stack(spans(lag))


def outcomes(channels, groups):
    # Retain joint outcomes. Keys encode (01-02,01-05) pass bits
    # for ten followed by eight. No per-second output.
    counters = {g: Counter() for g in GROUPS}
    for start in range(0, len(groups), 32):
        subset = groups[start:start + 32]
        chunks = [f.readframes(RATE * len(subset)) for f in channels]
        left = block(chunks[0], chunks[1]) <= 8
        right = block(chunks[0], chunks[2]) <= 8
        for group, a, b in zip(subset, left, right, strict=True):
            key = "".join(str(int(bit)) for bit in (a[0], b[0], a[1], b[1]))
            counters[group][key] += 1
    return counters


def extract(folder):
    for name, expected in DIGESTS.items():
        with (folder / name).open("rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == expected, name)
    data = {}
    with ZipFile(folder / "manual.zip") as source:
        for meeting in MEETINGS:
            def channel(k):
                return wave.open(str(folder / f"{meeting}.Array1-{k}.wav"), "rb")

            with channel("01") as a, channel("02") as b, channel("05") as c:
                require(a.getnchannels() == 1 and a.getsampwidth() == 2 and
                        a.getframerate() == RATE and a.getcomptype() == "NONE", "PCM")
                require(a.getparams() == b.getparams() == c.getparams(), "mismatch")
                seconds = a.getnframes() // RATE
                groups = marked_words(source, meeting, seconds)
                data[meeting] = dict(seconds=seconds, counts=outcomes([a, b, c], groups))
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    print(json.dumps(extract(args.folder), sort_keys=True, separators=(",", ":")))
