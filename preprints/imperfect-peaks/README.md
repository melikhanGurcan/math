# Source counts with missed arrivals and spurious windows

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Does the kind of error matter?** In the [six-window example](../acoustic-catalogues/), add a seventh window at each receiver so late that no complete direct and reflected pair can use it. Allowing one dropped arrival per receiver gives exactly four or six pulsing sites. Allowing one spurious window per receiver gives exactly three or five.

For separated groups of sites, Theorem 1 determines the complete set of source counts for arbitrary nonnegative budgets. It uses the number of sites, incident labels and maximum matching size in each group. Independent shifts smaller than the window radius preserve the formula. In the family of star forests with no additional windows, the largest possible number of runs of consecutive counts is

$$
\left\lceil\frac{\lfloor n/2\rfloor}{F+D+2}\right\rceil,
$$

where $F$ and $D$ are the respective minima of the spurious-window and dropped-path budgets across receivers. This extremum concerns the specified family.

**Can a design use fewer windows?** Section 8 adds two late labels to the six ordinary ones. With one error of each kind allowed at each receiver, the result is exactly four or six sites. In this construction eight windows suffice. The [companion study](../isolated-windows/) proves the minimum under the broader assumptions of Section 2.

## Evidence

| Component | Verification |
|---|---|
| Coverage by a fixed collection of masks of size at most two | [PartialCoverage](../../lean/IntervalCertificates/PartialCoverage.lean) proves the exact criterion using a maximum packing of disjoint pairs |
| Extension, outer enclosure and stopping | [FrozenCoverage](../../lean/IntervalCertificates/FrozenCoverage.lean) proves these for fixed hits and one mask per available site. Section 5 explains the reduction when a site has several masks. |
| Real arrival equations and receiver-specific budgets | [BudgetModel](../../lean/IntervalCertificates/BudgetModel.lean) defines feasibility without assuming any assignment to the graphs. [BudgetPhysical](../../lean/IntervalCertificates/BudgetPhysical.lean) derives separation and distinct positions from the numerical [schedule](../../lean/IntervalCertificates/BudgetSchedule.lean). |
| Theorem 1, formula (2) | [BudgetFormula](../../lean/IntervalCertificates/BudgetFormula.lean) proves both directions and invariance under the allowed shifts. [BudgetPhysical](../../lean/IntervalCertificates/BudgetPhysical.lean) gives the complete result as `Schedule.exactCounts`. |
| Realizing graph statistics with exactly the requested number of sites | [BudgetProjection](../../lean/IntervalCertificates/BudgetProjection.lean) extracts the graphs. [BudgetInstall](../../lean/IntervalCertificates/BudgetInstall.lean) realizes their counts with [explicit times](../../lean/IntervalCertificates/BudgetTimes.lean). [BudgetResources](../../lean/IntervalCertificates/BudgetResources.lean) proves the equivalence. |
| Gap count for the special family in Section 4 | Written proof with [finite checks](../../computations/imperfect-peaks/) |
| Arrival assignments with dropped paths | Written half-grid argument and [two exact searches](../../computations/imperfect-peaks/check.py) for budgets zero and one |
| Timing changes, merger convention and parameter relaxations | [Tables](../../computations/imperfect-peaks/expected.json) on synthetic records |

A dropped path consumes one allowance before arrivals are merged. Suppressing a whole merged peak can hide many arrivals. The count is the number of selected sites in the assumed catalogue. It carries no conclusion about the number of people in any environment. No field data were used.

## Citation

Gürcan, Melikhan (2026). *Source counts with missed arrivals and spurious windows*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on the source with the AMS packages, booktabs, geometry and TikZ installed.
