"""Recompute the accompanying tables. No third-party Python modules required."""
from pathlib import Path
import difflib
import subprocess
import sys

TABLES = (
    ("optimal-dual-certificates", "check.py", "expected.json"),
    ("optimal-dual-certificates/endpoints", "check_endpoints.py", "endpoints.json"),
    ("optimal-dual-certificates/endpoints", "verify_supports.py", "subsets.json"),
    ("full-delay-axis", "profile.py", "expected.json"),
    ("connected-pentagons", "check.py", "expected.json"),
    ("shortest-vectors", "check.py", "expected.json"),
    ("support-distribution", "distribution.py", "expected.json"),
    ("coefficient-stability", "check.py", "expected.json"),
    ("conditioned-delay", "check.py", "expected.json"),
    ("delay-uncertainty", "check.py", "expected.json"),
    ("optimal-box-supports", "check.py", "expected.json"),
    ("seven-block-gaps", "check.py", "expected.json"),
    ("acoustic-catalogues", "check.py", "expected.json"),
    ("signature-cells", "check.py", "expected.json"),
    ("imperfect-peaks", "check.py", "expected.json"),
    ("binaural-timing", "check.py", "expected.json"),
    ("isolated-windows", "check.py", "expected.json"),
    ("clock-paths", "check.py", "expected.json"),
    ("robust-shifts", "check.py", "expected.json"),
    ("robust-shifts", "quantization.py", "rounding.json"),
    ("group-counts", "check.py", "expected.json"),
    ("hidden-peaks", "check.py", "expected.json"),
    ("joint-projections", "check.py", "expected.json"),
    ("clock-rounding", "check.py", "expected.json"),
    ("meeting-overlap", "check.py", "expected.json"),
    ("microphone-pairs", "check.py", "expected.json"),
    ("group-counts", "direct.py", "direct.json"),
    ("group-ratio", "check.py", "expected.json"),
    ("hidden-peaks", "loads.py", "loads.json"),
    ("joint-projections", "growth.py", "growth.json"),
    ("group-ratio", "restricted.py", "restricted.json"),
    ("group-ratio", "horizons.py", "horizons.json"),
    ("group-ratio", "allowance.py", "allowance.json"),
    ("joint-projections", "stability.py", "stability.json"),
    ("joint-projections", "raw.py", "raw.txt"),
    ("shared-centers", "check.py", "expected.json"),
    ("timing-blocks", "check.py", "expected.json"),
    ("anchored-sites", "check.py", "expected.json"),
    ("shared-centers", "point.py", "point.json"),
    ("timing-blocks", "robust.py", "robust.json"),
    ("masked-capacity", "check.py", "expected.json"),
    ("joint-projections", "reverse.py", "reverse.json"),
    ("shared-centers", "mixed.py", "mixed.json"),
    ("timing-blocks", "bounded.py", "bounded.json"),
    ("masked-capacity", "certificates.py", "certificates.json"),
    ("joint-projections", "small.py", "small.json"),
    ("shared-centers", "triples.py", "triples.json"),
    ("clock-repair", "check.py", "expected.json"),
    ("timing-blocks", "double.py", "double.json"),
    ("masked-capacity", "intervals.py", "intervals.json"),
    ("joint-projections", "nine.py", "nine.json"),
    ("clock-repair", "batches.py", "batches.json"),
    ("clock-repair", "compare.py", "compare.json"),
    ("timing-blocks", "sign.py", "sign.json"),
    ("masked-capacity", "switches.py", "switches.json"),
    ("masked-capacity", "ranges.py", "ranges.json"),
    ("joint-projections", "twelve.py", "twelve.json"),
    ("clock-repair", "centre_tests.py", "centres.json"),
    ("clock-repair", "lp-summary.py", "lp-summary.json"),
    ("clock-repair", "edge-summary.py", "edge-summary.json"),
    ("timing-blocks", "slice.py", "slice.json"),
    ("timing-blocks", "slice-refine.py", "slice-refine.json"),
    ("support-languages", "check.py", "expected.json"),
    ("timing-blocks", "ratio.py", "ratio.json"),
    ("timing-blocks", "ratio-affine.py", "ratio-affine.json"),
    ("clock-repair", "separation.py", "separation.json"),
    ("clock-repair", "long-summary.py", "long-summary.json"),
    ("joint-projections", "terminal.py", "terminal.json"),
    ("masked-capacity", "weighted.py", "weighted.json"),
    ("timing-blocks", "anchor.py", "anchor.json"),
    ("timing-blocks", "distinct.py", "distinct.json"),
    ("joint-projections", "shortening.py", "shortening.json"),
    ("clock-repair", "routes.py", "routes.json"),
    ("masked-capacity", "runs.py", "runs.json"),
    ("timing-blocks", "mean.py", "mean.json"),
    ("joint-projections", "early.py", "early.json"),
    ("clock-repair", "unique.py", "unique.json"),
    ("clock-repair", "unique_box.py", "unique_box.json"),
    ("masked-capacity", "integer.py", "integer.json"),
)


def verify(root):
    for folder, program, reference in TABLES:
        cwd = root / folder
        target = cwd / reference
        cmd = [sys.executable, "-IB", "-X", "utf8"]
        if sys.flags.optimize:
            cmd.append("-O")
        result = subprocess.run(cmd + [program], cwd=cwd, capture_output=True, timeout=240)
        if result.returncode:
            sys.stderr.buffer.write(result.stderr)
            raise SystemExit(f"Calculation failed in {folder}/{program}")
        expected = target.read_text(encoding="utf-8")
        observed = result.stdout.decode("utf-8").replace("\r\n", "\n")
        if expected != observed:
            delta = difflib.unified_diff(expected.splitlines(), observed.splitlines(),
                                         fromfile=reference, tofile=program, lineterm="")
            print("\n".join(delta)[:1600], file=sys.stderr)
            raise SystemExit(f"Mismatch in {folder}/{program}")
        print(f"Matched {folder}/{reference}", flush=True)
    print(f"Reproduced {len(TABLES)} tables. The Lean build is a separate check.")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parent)
