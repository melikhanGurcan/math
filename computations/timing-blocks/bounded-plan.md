# A third acquisition pass and a bounded jump in annotation time

20 December 2026. This plan was recorded locally before attempting this
pass or evaluating bounded profiles. There is no external timestamp. The
unrestricted jump results and the earlier outcomes were already known.

## Acquisition

Keep the order and channel definitions from [the primary plan](plan.md).
Exclude ES2011a as before. Use the same AMI Edinburgh mirror and first
check the SHA-256 of the manual 1.6.2 archive against [the pinned
digest](sha256.json). If it cannot be obtained or verified, stop this
pass and report the precise missing prerequisite. Do not treat skipped
channels as failed requests. Follow any access restriction. Otherwise
attempt Array1 channels 01, 02 and 05 once per meeting, with one retry
only for missing files in the same pass. Keep successful partial files
only for that retry. Accept a combined triple only from the same meeting,
mirror, recording names, session of acquisition and verified annotation
version. Store hashes before retry and compare again before extraction.
If a channel also has a retained hash from the immediately preceding
pass, require equality. An older hash cannot replace missing audio.
Do not trust a changed or truncated copy. Verify mono PCM format, duration,
equal frame count and four timed tracks as in the primary plan. Do not
retain waveform samples or transcript text in the study package.

Keep new complete meetings separate from the earlier sets. Report the
two paired quotas, 11 offsets, rotation and shortest local reassignment
of the primary plan for all complete new triples. Take the first two per
room for the new balanced mean only when each room supplies at least two.
Report every omission. Do not select by scores or label frequencies.

## Sensitivity study on frozen data

Separate ES2011a and the earlier six, both quotas, exactly as in the
[second pass](retry.md). Retain the split definition, X positions, no
exchanges, and both offsets in the closed range from −500 to 500 ms.
For each real budget from zero to 1000 ms, bound the absolute difference
of the two offsets by the budget. Minimize the contrast among defined
assignments. Report any undefined assignments. At equal contrast prefer
the least infimum of the required offset difference, then earliest split
and lexicographically first pair of cell indices. Distinguish attained
budgets from open thresholds, including at zero. Report all changes, the
first strict loss relative to the constant minimum, and the threshold
for the unrestricted minimum. Recheck by an independent enumeration of
splits and cell pairs on the frozen records and with small synthetic
tests. Treat this exercise as descriptive, without population inference.
