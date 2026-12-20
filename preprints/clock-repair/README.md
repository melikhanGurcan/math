# How much extra timing tolerance restores agreement?

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye\
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)\
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)\
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

Three predictions are $0$, $c+3/4$ and $2c$, with $-1\le c\le 1$. A common time within $1/4$ of each is impossible. How far would the windows have to expand? Expanding every radius by $1/8$ works. Expanding just the second takes $1/4$. Both amounts are optimal.

For finitely many observations with affine dependence on one bounded clock, the lower and upper bounds of a row expand at the same nonnegative rate. Zero rates keep observations fixed. A violated comparison can involve as few as one observation and needs at most three. A positive finite optimum has a checkable witness and an attaining comparison. If no finite expansion works, a comparison with zero rate explains why.

| Question | Evidence |
|---|---|
| How do the comparisons recover a clock and a common time? | Sections 2–3 and [eliminate](../../lean/IntervalCertificates/ClockRepair.lean) |
| Which comparison gives the exact radius or a permanent obstruction? | [weighted and radius](../../lean/IntervalCertificates/ClockRepairRadius.lean) |
| Which observations can resolve one obstruction? | Section 4 and [smallLine, blockers and branch](../../lean/IntervalCertificates/ClockRepairDelete.lean) |
| How were the finite results checked? | Section 5, [reproduction instructions](../../computations/clock-repair/) and [extended results](../../computations/clock-repair/full.json) |

The formal branching theorem treats feasibility at a proposed radius with a deletion budget. The optimization recursion and operation counts have written proofs. The examples are synthetic. The exact Python calculation is checked against separate elimination and exhaustive deletion on small instances. For the related fixed-tolerance problem see [shared centres](../shared-centers/).

## How many comparisons are needed?

Sections 6–9 give an alternative to listing all triples. At a failed test, resolve the whole group of comparisons belonging to a single tight pair. The next failed pair must have a strictly smaller rate of movement of its clock bound. Pair selection can be arbitrary at ties. The formal development covers the [pivot criterion](../../lean/IntervalCertificates/ClockRepairPivot.lean), [batch](../../lean/IntervalCertificates/ClockRepairJump.lean), [nonreturn](../../lean/IntervalCertificates/ClockRepairPass.lean), [strict rate drop](../../lean/IntervalCertificates/ClockRepairSpeed.lean) and [finite resolution](../../lean/IntervalCertificates/ClockRepairRun.lean).

The geometric bound on the number of failures, the operation count and a family requiring linearly many jumps have written proofs. In the [paired comparison](../../computations/clock-repair/plan.md), the batch code lost on all 12 four-row cases and won on all 12 cases at each of 16, 32 and 64 rows. These comparisons concern two Python programs on synthetic examples. [Reproduction](../../computations/clock-repair/) · [Summary](../../computations/clock-repair/compare.json) · [Trace checks](../../computations/clock-repair/batches-full.json).

## A sharp bound from the middle slope

Suppose there are $g$ distinct slopes. Sections 10–12 use a different choice of batch. A violated triple has a middle row. Resolve both orientations for **every row with that middle slope**, taking all strict left and right neighbours. Each jump permanently clears one interior slope. The number of failed groups, including a final permanent obstruction, is at most $\max(0,g-2)$. A family with two fixed point rows and $m$ moving rows reaches this bound for every $m\ge 1$.

For one orientation of one middle row, the decision reduces to the sign of a sum of two maxima of affine functions. A median crossing test discards lines while preserving the decision for every radius. This gives linear work per orientation and quadratic arithmetic work overall. The count concerns the grouped algorithm. The earlier pivot algorithm keeps its own bound.

| Result | Lean evidence |
|---|---|
| Selecting a group from a failed pivot, counting interior slopes | [ClockCentre](../../lean/IntervalCertificates/ClockCentre.lean) |
| Progress, sharp upper bound and certified resolution | [ClockCentreRun](../../lean/IntervalCertificates/ClockCentreRun.lean) |
| Separating the two sides and preserving strict failure under pruning | [ClockCentreEnvelope](../../lean/IntervalCertificates/ClockCentreEnvelope.lean) and [ClockCentrePrune](../../lean/IntervalCertificates/ClockCentrePrune.lean) |
| Active pivots, attaining jumps and exact optimum for every staircase size | [ClockCentreStair](../../lean/IntervalCertificates/ClockCentreStair.lean) and [ClockCentreSharp](../../lean/IntervalCertificates/ClockCentreSharp.lean) |

[Grouped solver](../../computations/clock-repair/centres.py) · [Exact checks](../../computations/clock-repair/centre_tests.py) · [Full results](../../computations/clock-repair/centres-full.json)

The [LP comparison and endpoint study](../../computations/clock-repair/lp-study.md) describes the separate numerical experiments and [endpoint lemmas](../../lean/IntervalCertificates/ClockEdgePrefix.lean). The LP route won all 30 comparisons on the first 256-row panel. The second panel used different inputs and an additional endpoint step. The timings do not give a universal ranking.

## Citation

Gürcan, Melikhan (2026). *How much extra timing tolerance restores agreement?* Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, geometry, booktabs and TikZ.
