# Two forbidden counts determine local acoustic capacity

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye\
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)\
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)\
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How many missing source counts must be considered when adding sites?** Once two graph profiles are available, at most two counts decide every trial size in a delay group. The same two counts suffice for all sizes. If an increase is impossible, a single count can explain the failure at that size and all larger sizes. The count need not be the same across groups.

For example, take six ordinary labels, seven required hits, three permitted single hits and all pairs available. To keep the set of source counts within `{6, 7}`, the group can hold five sites when the overall site count is seven. When the total reaches ten, the group can hold at most four sites. The limiting forbidden count changes from five to eight.

## Results and evidence

| Question | Paper and proof |
|---|---|
| Which missing count prevents growth? | Section 2 and [GroupMaskSingle](../../lean/IntervalCertificates/GroupMaskSingle.lean) give a common forbidden count for all larger permitted graphs. |
| How do two tests work for all sizes? | Section 3 and [GroupCross](../../lean/IntervalCertificates/GroupCross.lean) use the last forbidden count on the decreasing side of a crossing and the first on the increasing side. |
| Can the input tables avoid a search over all permitted edge subsets? | Sections 4 and 5 apply the Tutte–Berge formula, subset recurrence and set partitioning by inclusion and exclusion. Section 7.1 relates the partition rule to [decomposition](../../lean/IntervalCertificates/GroupCut.lean), [table entries](../../lean/IntervalCertificates/GroupCutTable.lean), [matching bounds](../../lean/IntervalCertificates/GroupCutMatching.lean) and [the profiles](../../lean/IntervalCertificates/GroupCutProfile.lean). |
| How can one check a capacity certificate? | Section 6 uses [small conflicts](../../lean/IntervalCertificates/GroupMask.lean), [the first omitted edge](../../lean/IntervalCertificates/GroupMaskSearch.lean) and [upper bounds](../../lean/IntervalCertificates/GroupMaskBound.lean). |
| How many first blocks can a sweep try? | Sections 8 and 9 give a [bound for distinct trials](../../lean/IntervalCertificates/GroupCutSparse.lean) and an exact worst-case count using [reachability](../../lean/IntervalCertificates/GroupCutReach.lean). |
| Which scores are necessary to exclude the next size? | Section 10 and [the prefix inequalities](../../lean/IntervalCertificates/GroupCutFrontier.lean) give the least table in a specified proof format. Section 11 uses [an independent reader](../../computations/masked-capacity/reader.py) and [reproducible checks](../../computations/masked-capacity/). |
| Does the matching bound always have a witness? | Section 12 proves equality for finite simple graphs by [matching exchange](../../lean/IntervalCertificates/GroupBergeExchange.lean), [exposable classes](../../lean/IntervalCertificates/GroupBergeClass.lean) and [induction](../../lean/IntervalCertificates/GroupBergeBarrier.lean). |
| Which edges can vary independently? | Section 13 computes the [greatest number](../../lean/IntervalCertificates/GroupBergeInterval.lean) and [greatest weight](../../lean/IntervalCertificates/GroupBergeWeighted.lean) of free edges preserving matching size. Sections 14 and 15 give [endpoint tests for all source counts](../../lean/IntervalCertificates/GroupBergeCounts.lean) and [test the two objectives](../../computations/masked-capacity/intervals.py). |
| Which widths preserve every count? | Sections 14–16 give the [quota](../../lean/IntervalCertificates/GroupCountQuota.lean), [minimum size](../../lean/IntervalCertificates/GroupCountLower.lean), [maximum size](../../lean/IntervalCertificates/GroupCountUpper.lean), [simultaneous endpoints](../../lean/IntervalCertificates/GroupCountWindow.lean), [all widths](../../lean/IntervalCertificates/GroupCountWidth.lean) and [empty case](../../lean/IntervalCertificates/GroupCountEmpty.lean). |
| Can the lower size avoid a search over supports? | Section 16 uses [auxiliary assignments](../../lean/IntervalCertificates/GroupCountAssign.lean) and [binary prices](../../lean/IntervalCertificates/GroupCountDummy.lean). The [forward](../../lean/IntervalCertificates/GroupCountLift.lean) and [reverse](../../lean/IntervalCertificates/GroupCountProject.lean) constructions give the perfect matching equivalence. Section 17 uses [connected pieces](../../lean/IntervalCertificates/GroupCountPiece.lean), [exchanges](../../lean/IntervalCertificates/GroupCountSwap.lean), [priorities](../../lean/IntervalCertificates/GroupCountLex.lean) and [a common price](../../lean/IntervalCertificates/GroupCountPrice.lean). |
| How are the answers checked? | Section 18 proves [price inequalities](../../lean/IntervalCertificates/GroupCountDual.lean), [odd-set obstructions](../../lean/IntervalCertificates/GroupCountDeficit.lean), [binary price certificates](../../lean/IntervalCertificates/GroupCountDirect.lean) and [optimal lower graphs](../../lean/IntervalCertificates/GroupCountCertificate.lean) with a [separate proof reader](../../computations/masked-capacity/switchproof.py). Section 19 optimizes nonnegative switch weights. |
| Can one interval work across different budgets and totals? | Section 20 [reduces the whole range](../../lean/IntervalCertificates/GroupCountRange.lean) to one [restricted query](../../lean/IntervalCertificates/GroupCountUniform.lean). Section 21 reports [single-setting](../../computations/masked-capacity/switches.py) and [joint checks](../../computations/masked-capacity/ranges.py). |
| What about multiple delay groups? | The [installed layout test](../anchored-sites/) combines the local capacities and checks the original mandatory graphs at the proposed total. |

At a fixed matching limit `j`, the sweep visits at most polynomially many states in the label count. For `j = 1` on the six-label example it tries 71 first blocks. To rule out six edges, the threshold test reduces this to 59 trials and 28 recorded scores. The least-table claim concerns only this certificate format.

The original conditional Lean results remain available. `Berge.attained` constructs a matching and a separator bound of equal size. `exactProfile`, `exactWidth`, `exactSafe` and `exactExclusion` discharge the barrier hypothesis on finite simple graphs. The formal proofs also include the general trial bound and a reachability criterion. The exact sum, its asymptotic evaluation, the inclusion–exclusion algorithm and the weighted count-preserving prefix algorithm are written arguments. The Python programs and enumerations have separate checks.

On four labels with all pairs allowed, no installed edges and no missed paths, a three-edge star has two free edges at fixed matching size. At four required hits and three total sites it has zero free edges preserving all counts. Both widths are local. The joint installation still needs the proposed total.

For a second example, take three labels, one current edge, no compulsory edges and two sites in total. With three required hits, the budgets of zero and one missed hit separately allow one and two switches. Together they allow none. The interval for the entire range follows from a single restricted query.

The two-count result concerns a single slot and fixed target. It does not assert that two counts describe every candidate graph or that finding the profiles is easy. The model uses separated synthetic schedules.

## Citation

Gürcan, Melikhan (2026). *Two forbidden counts determine local acoustic capacity*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, geometry, booktabs and TikZ.
