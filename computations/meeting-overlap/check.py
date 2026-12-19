"""Check aggregate AMI span counts using only the Python standard library."""
import hashlib
import json
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
PIN = "db9d1ae1ebc6a1d24225ce43ffdc6413c82c3f63d72ea6c98c621698bf5d9355"
SECONDS = {"ES2002a": 1272, "ES2005a": 477, "IS1000a": 1582}
GROUPS = ("solo", "overlap", "other")
PAIRS = ("01-05", "01-02")
METHODS = ("peak10", "peak8", "xc10", "xc8")


def require(test, message):
    if not test:
        raise ValueError(message)


def summarize(rows):
    sample = []
    for *spans, count in rows:
        require(all(type(x) is int for x in [*spans, count]) and count > 0, "count")
        a, b, c, d = spans
        require(0 <= b <= a <= 3198 and 0 <= d <= c <= 20, "span range")
        radii = tuple((value + 3) // 4 for value in spans)
        require(all((r == 0 or 4 * (r - 1) < x) and x <= 4 * r
                    for x, r in zip(spans, radii, strict=True)), "minimum radius")
        sample.extend([radii] * count)
    require(len(sample) > 0, "empty group")
    result = {"n": len(sample)}
    for label, values in zip(METHODS, zip(*sample), strict=True):
        result[label] = dict(median_radius=median(values), pass_r2_count=sum(r <= 2 for r in values))
    return result


def main():
    raw = (HERE / "features.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PIN, "features digest")
    meetings = json.loads(raw)["meetings"]
    require(meetings.keys() == SECONDS.keys(), "meetings")
    output = {}
    pooled = {pair: {g: [] for g in GROUPS} for pair in PAIRS}
    for meeting, seconds in SECONDS.items():
        row = meetings[meeting]
        require(row["seconds"] == seconds and row["pairs"].keys() == set(PAIRS), "channels")
        result = {}
        for pair in PAIRS:
            groups = row["pairs"][pair]
            require(set(groups) == set(GROUPS), "group labels")
            for label, runs in groups.items():
                keys = [tuple(r[:-1]) for r in runs]
                require(keys == sorted(set(keys)), "histogram order")
                pooled[pair][label].extend(runs)
            result[pair] = {g: summarize(groups[g]) for g in GROUPS}
            require(sum(s["n"] for s in result[pair].values()) == seconds, "seconds")
        for group in GROUPS:
            require(result["01-05"][group]["n"] == result["01-02"][group]["n"], "pair size")
        output[meeting] = dict(seconds=seconds, pairs=result)
    all_groups = {p: {g: summarize(rows) for g, rows in tab.items()} for p, tab in pooled.items()}
    return dict(meetings=output, pooled=dict(seconds=sum(SECONDS.values()), pairs=all_groups))


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
