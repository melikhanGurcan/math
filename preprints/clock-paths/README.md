# Counting optimal supports after clock-path expansion

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Two linear programs with the same projected feasible set can have very different numbers of optimal certificate supports.** In a synthetic delay model, replace one inequality by two paths through separate intermediate variables. The largest attainable number of supports increases from 56 to 120. The number of possible counts increases from 14 to 19.

The calculation starts from the [optimal face of a shifted box](../shortest-box-proofs/). Every strictly positive multiplier contributes one label, including redundant bounds. In the expanded system both edges of a used path count separately and the deleted row contributes no label. A support counts once regardless of how many certificates realize it.

## Results

| Parallel paths for row 23 | Distinct attainable counts | Two largest counts |
|---|---:|---:|
| 1 | 14 | 56 and 48 |
| 2 | 19 | 120 and 112 |
| 3 | 23 | 248 and 240 |
| $n\ge3$ | 23 | $2^{n+5}-8$ and $2^{n+5}-16$ |

## A signed count for networks

Two diamonds in series have four shortest paths, fifteen nonempty families of paths and nine distinct unions. Theorem 3 counts **distinct nonempty unions of shortest paths** in a finite directed network with positive real lengths. It permits cycles, parallel labels and unreachable vertices. The source and sink must be distinct, with no edge entering the source or leaving the sink.

Give a union $X$ rank $|X|-v(X)$, where $v(X)$ counts internal vertices touched by its edges. If there is a route, the number of odd-rank unions exceeds the number of even-rank unions by one. If there is no route, both counts vanish. In particular the number of unions is odd exactly when the sink is reachable.

Theorem 4 includes the empty union. Between any two strictly nested unions, the interval including both endpoints contains equally many members of each rank parity. Every cover increases rank by one. In particular, every interval of rank two contains exactly two intermediate unions.

## Recovering values from upper totals

Let $f(X)$ be an integer value recorded for each union. The interval identity recovers $f$ from totals $H(X)$ taken over unions containing $X$.

$$
H(X)=\sum_{Y\supseteq X}f(Y),\qquad
f(A)=\sum_{X\supseteq A}(-1)^{\kappa(X)-\kappa(A)} H(X).
$$

Here $\kappa(X)=|X|-v(X)$. In the paper's three-path example the four totals above one path are 16, 10, 10 and 6. The signed sum $16-10-10+6=2$ gives the number of edges in that path. This inversion assumes the totals are available.

## Formal scope

The Lean declarations in `IntervalCertificates.Axis.DelayBox.Count.Clock` cover Section 3, including all positive numbers of parallel paths, arbitrary real splits of their common radius coefficient, and all admissible shifted boxes with positive displacement.

| Claim | Source |
|---|---|
| Elimination of intermediate potentials and balanced flow | [ClockEdges](../../lean/IntervalCertificates/ClockEdges.lean) |
| Correspondence between flow supports and original labels | [ClockChoices](../../lean/IntervalCertificates/ClockChoices.lean) |
| Exact formula for a fixed box | [ClockCount](../../lean/IntervalCertificates/ClockCount.lean) |
| All attainable exponent pairs and rational witnesses | [ClockSpectrum](../../lean/IntervalCertificates/ClockSpectrum.lean) |
| Number of distinct counts and the two largest | [ClockExtrema](../../lean/IntervalCertificates/ClockExtrema.lean) |
| Projection and dual compression in the original six coordinates | [ClockSystem](../../lean/IntervalCertificates/ClockSystem.lean) |
| Full edge labels, exact count and spectrum | [ClockLabels](../../lean/IntervalCertificates/ClockLabels.lean) |

Theorems 3 and 4 and both consequences in Section 8 use the separate namespace `IntervalCertificates.PathParity`. The proof of Theorem 3 constructs a shortest distance and a certifying potential. The input graph can have cycles. Every shortest walk in this setting is simple by strict positivity.

| Claim | Source |
|---|---|
| An edge survives every local choice of forbidden directions | [ParityLive](../../lean/IntervalCertificates/ParityLive.lean) |
| Signed cancellation including the empty selection | [ParitySigned](../../lean/IntervalCertificates/ParitySigned.lean) |
| Exact difference after removal of the empty selection | [ParityCount](../../lean/IntervalCertificates/ParityCount.lean) |
| Path unions are precisely the balanced selections in an increasing network | [ParityPaths](../../lean/IntervalCertificates/ParityPaths.lean) |
| Attaining walks and paths in the graph of tight edges | [ParityShortest](../../lean/IntervalCertificates/ParityShortest.lean) |
| Shortest distances and potentials from finite edge sets | [ParityTrails](../../lean/IntervalCertificates/ParityTrails.lean) |
| Theorem 3, including the unreachable case | [ParityTheorem](../../lean/IntervalCertificates/ParityTheorem.lean) |
| Touched vertices and residual rank | [ParityResidual](../../lean/IntervalCertificates/ParityResidual.lean) |
| Existence of an extension of relative rank one | [ParitySegment](../../lean/IntervalCertificates/ParitySegment.lean) |
| Signed cancellation within an interval of balanced selections | [ParityInterval](../../lean/IntervalCertificates/ParityInterval.lean) |
| Theorem 4, all intermediate ranks and the characterization of covers | [ParityGrading](../../lean/IntervalCertificates/ParityGrading.lean) |
| Rank-two intervals and integer inversion | [ParityConsequences](../../lean/IntervalCertificates/ParityConsequences.lean) |

The transfer to general network certificates in Theorem 2 and its spectrum consequence remain written proofs. [Exact computations](../../computations/clock-paths/) include 24,576 weighted network cases and 18,727 intervals. The model is synthetic. No field performance is claimed.

## Citation

Gürcan, Melikhan (2026). *Counting optimal supports after clock-path expansion*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the PDF with two passes of pdfLaTeX on `paper.tex` using AMS packages, geometry, booktabs and TikZ.
