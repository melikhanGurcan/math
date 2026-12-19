# Counting certificate support families and prescribing gaps in active row counts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How many different answers survive a coefficient change?** The seven-block chain has 588,245 products of coordinate cells but only 193,411 different families of labelled certificate supports. Counting the families of inclusion-minimal supports gives exactly the same answer.

Within a single family the possible counts of active extra rows need not fill an interval. For example, the word `2066205` gives exactly one or three, omitting two. More generally, every subset of the first $k$ positive integers occurs at length $2k+(k\bmod 2)$ for both all and inclusion-minimal supports. Even the singleton containing $k$ requires this length. The measurement here is the number of positive extra-row weights. A physical interpretation would require a separate model.

## Verification map

| Manuscript result | Evidence |
|---|---|
| Section 2. Minimal families, inactive coordinates and a two-block collision | [Collision](../../lean/IntervalCertificates/Collision.lean) builds on [support decomposition](../../lean/IntervalCertificates/DecompositionAt.lean) |
| Theorem 2. Erasure of an arbitrary prefix and the terminal cases | [PrefixBarrier](../../lean/IntervalCertificates/PrefixBarrier.lean) |
| Theorem 1. Support equality and least words | [Real paths](../../lean/IntervalCertificates/AutomatonPaths.lean), [comparison](../../lean/IntervalCertificates/AutomatonCompare.lean), [lexical selection](../../lean/IntervalCertificates/AutomatonLex.lean), [family count](../../lean/IntervalCertificates/AutomatonCount.lean) |
| Initial values and recurrence of the displayed ten-state table | [LanguageCounts](../../lean/IntervalCertificates/LanguageCounts.lean) |
| Theorem 3. Prescribed projections, including the minimal case | Written construction and [exact tests](../../computations/support-languages/check.py) |
| Reverse transition costs, witnesses and optimality | [OpeningStep](../../lean/IntervalCertificates/OpeningStep.lean), [ReverseCosts](../../lean/IntervalCertificates/ReverseCosts.lean), [ReverseSweep](../../lean/IntervalCertificates/ReverseSweep.lean) |
| Worst minimum and exact threshold over real slopes | [ProjectionBound](../../lean/IntervalCertificates/ProjectionBound.lean) and [RealThreshold](../../lean/IntervalCertificates/RealThreshold.lean) |
| Section 7. First gap for all supports | [Finite search and results](../../computations/support-languages/expected.json) |

The maximum recurrence now has a Lean proof from the real equations through to the sharp threshold. For the separate counting problem, Lean proves [mask closure](../../lean/IntervalCertificates/AutomatonMasks.lean) and the [transfer under a refinement hypothesis](../../lean/IntervalCertificates/AutomatonReduction.lean). The 25-state and ten-state reductions use Python. The construction for prescribed subsets remains a written argument. See also the [seven-block study](../seven-block-gaps/). The [calculation notes](../../computations/support-languages/) explain how to reconstruct the tables and cross-check short words by direct rational elimination.

## Citation

Gürcan, Melikhan (2026). *Counting certificate support families and prescribing gaps in active row counts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the article with two passes of pdfLaTeX on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
