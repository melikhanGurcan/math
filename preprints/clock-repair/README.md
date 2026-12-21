# How much extra timing tolerance restores agreement?

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 21 December 2026 · Istanbul, Türkiye\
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

## Can a larger jump cost more?

Sections 12–16 compare three rules after the endpoint stage. At a failed pivot, select the first pivot row's slope if there is any failed exterior comparison on the left. Otherwise select the second row's slope. The combined rule resolves the pivot and the selected group from the **same scan**, jumping to the larger required radius. Every finite jump clears a middle slope and rules out the current rate at future failures.

For $m \ge 3$ the examples give the following exact failure counts. The final successful scan is excluded. Every example has optimum radius $m$ and common time and clock zero.

| Family | Pivot | Group | Combined |
|---|---:|---:|---:|
| One interior slope | $m$ | 1 | 1 |
| Reflected staircase | 2 | $m$ | 2 |
| Skipped slope | $m-1$ | 2 | $m-1$ |

In the third family, the group rule visits radius 1. At that radius a second row at the selected slope exposes the optimum immediately. The combined jump to $7/3$ skips that choice. Thus taking the larger jump can cost arbitrarily many times the smaller count. The example depends on the stated priority. It gives no universal ranking of running times.

| Result | Lean evidence |
|---|---|
| Unique active pairs, strict envelope, selected slope and forced routes | [ClockSplit](../../lean/IntervalCertificates/ClockSplit.lean), [ClockSplitPolicy](../../lean/IntervalCertificates/ClockSplitPolicy.lean) |
| Combined steps use at most the smaller of the distinct-rate and interior-slope bounds | [ClockSplitBound](../../lean/IntervalCertificates/ClockSplitBound.lean) |
| First two families, including both directions of unbounded separation | [Merged](../../lean/IntervalCertificates/ClockSplitMerged.lean), [Mirror](../../lean/IntervalCertificates/ClockSplitMirror.lean), [Group](../../lean/IntervalCertificates/ClockSplitGroup.lean), [Pivot](../../lean/IntervalCertificates/ClockSplitPivot.lean), [Counts](../../lean/IntervalCertificates/ClockSplitCounts.lean) |
| Skipping a useful slope and the resulting unbounded loss | [Skip](../../lean/IntervalCertificates/ClockSplitSkip.lean), [SkipGroup](../../lean/IntervalCertificates/ClockSplitSkipGroup.lean), [SkipPivot](../../lean/IntervalCertificates/ClockSplitSkipPivot.lean), [SkipCounts](../../lean/IntervalCertificates/ClockSplitSkipCounts.lean) |

The formal routes specify the mathematical choice rule. The [exact trace checks](../../computations/clock-repair/separation.py) cover implementations and the separate five-row example on finite inputs. The [longer timing study](../../computations/clock-repair/long-study.md) compares implementation costs.

## Can both separate rules finish much earlier?

Yes. In Sections 17–19 both separate rules need exactly three updates while their union takes $m-2$ for every integer $m\ge6$. At $m=64$ this gives 3, 3 and 62 updates. The pivot rule visits radius one and the group rule visits radius three. The larger-jump rule skips both shortcuts. The [exact count theorem](../../lean/IntervalCertificates/ClockRouteCounts.lean) uses explicit integer rows, unique pivots and the stated left-first priority.

The [capped race](../../lean/IntervalCertificates/ClockRouteBudget.lean) retains both paths. Give each lane $B$ work slots and a separate cap of $D$ updates. By turn $2B$ at least one path has finished exactly when at least one qualifies at both limits. Section 20 distinguishes this abstract guarantee from the [list charges](../../computations/clock-repair/routes.py). Section 21 gives a written arithmetic separation for the specified fresh-scan implementation on sorted rows. The work estimates and ten-row instance have no Lean implementation claim.

## What if all slopes differ?

The loss can still grow arbitrarily large. Sections 22–23 give $m+7$ rows with distinct slopes, unique maximizing pairs and update counts $3,3,m-2$ for every $m\ge6$. Each of two specially chosen rows has a nearby partner that moves rapidly and a more distant rigid partner. The pivot and the entire group can therefore demand different expansions even with just one row per slope.

| Claim | Evidence |
|---|---|
| The integer instance at $m=6$ has distinct slopes, optimum 6 and exact counts 3, 3, 4 | [Rows and unique pivots](../../lean/IntervalCertificates/ClockUniqueRows.lean), [comparison tests](../../lean/IntervalCertificates/ClockUniqueTests.lean) and [exact counts](../../lean/IntervalCertificates/ClockUniqueCounts.lean) in Lean |
| Strict loss with a unique pair at every radius admitting a combined jump needs at least four combined updates and six distinct slopes | [Lean lower bounds](../../lean/IntervalCertificates/ClockUniqueLower.lean) |
| Seven rows with positive widths and rates keep counts 4, 4, 5 throughout independent changes of up to $1/100$ in every entry | Section 24 and the [exact interval certificate](../../computations/clock-repair/unique_box.py) |
| The stated fresh-list implementation costs $\Theta(m^4)$ for either separate path and $\Theta(m^5)$ for their union in a specified integer charge model | Section 25 and the [reproduction notes](../../computations/clock-repair/#distinct-slopes-and-stable-losses) |
| Strict loss in four updates forces a specific ordering of the first two jumps | Section 26. [Lean](../../lean/IntervalCertificates/ClockUniqueTerminal.lean) proves persistence and the order for three, three and four moves with uniqueness at every radius admitting a combined move. The written proof only requires uniqueness at visited failures. |

The general distinct-slope family has a written proof and [exact sample checks](../../computations/clock-repair/unique-full.json). Six rows remain open. Costs count arithmetic in the specified implementation. All examples are synthetic.

## Citation

Gürcan, Melikhan (2026). *How much extra timing tolerance restores agreement?* Research draft, Dizzy Audio Yazılım A.Ş., 21 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, geometry, booktabs and TikZ.
