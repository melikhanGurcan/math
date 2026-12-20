# Clock rounding and worst-case timing shifts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can every pair of clock offsets admit a perfect alignment even though no fixed selection does?** Yes. Require the pair $(0,0)$ and at least one of $(5/4,1)$, $(3/4,5/4)$, $(5/4,3/4)$ or $(3/4,1)$. After rounding the two timestamps separately, a phase-dependent choice always matches the required lag exactly. Choosing before the offsets are known costs half a sample of adjustment per timestamp in the worst case.

Five labels, including the mandatory one, are necessary for this effect at zero adaptive radius and quota two. Ten phase tests suffice to prove it. A candidate that forces the full loss when fixed can cover at most three tests at zero radius. This size minimum concerns the given quota and zero adaptive radius.

For a fixed set of $n$ labels, at most $n^2$ phase pairs give its exact worst span. The relevant phases follow directly from the timestamps. The fitted displacement may vary with both phases. The label choice is fixed in this first problem.

## Verification map

The Lean namespace is `IntervalCertificates.Acoustic.Phase`. Results are stated for every nearest-integer function with even ties. [PhaseNearest](../../lean/IntervalCertificates/PhaseNearest.lean) proves that exactly one such function exists on all reals.

| Claim | Source |
|---|---|
| Theorem 1, ordered pair costs and finite tests | [increment, extremum](../../lean/IntervalCertificates/PhaseExtremum.lean), [attained, robust, sampled, quota](../../lean/IntervalCertificates/PhaseCriterion.lean) |
| Rounding at a fixed phase and the extremal examples | [PhaseBounds](../../lean/IntervalCertificates/PhaseBounds.lean) |
| Theorem 2, one synchronized perturbation near arbitrary phases | [neighborhood, commit](../../lean/IntervalCertificates/PhaseSelection.lean) |
| Theorem 2, both threshold spans and the bound on their difference | [minimax](../../lean/IntervalCertificates/PhaseMinimax.lean) |
| Five-label example | [fiveSelection, fiveHard](../../lean/IntervalCertificates/PhaseAnchor.lean), [fiveSharp](../../lean/IntervalCertificates/PhaseQuota.lean) |
| Theorem 3, four phase points and ten ordered tests | [patternAt, patternFamily](../../lean/IntervalCertificates/PhasePatterns.lean), [finiteTable, fewProbes](../../lean/IntervalCertificates/PhaseProbes.lean) |
| Theorem 3, lower bound with a mandatory origin | [threeHits, fourNecessary](../../lean/IntervalCertificates/PhaseObstruction.lean), [quarterFails, fiveNecessary](../../lean/IntervalCertificates/PhaseLeast.lean) |
| Zero loss with a single eligible set and even translations | [zeroLoss, evenShift](../../lean/IntervalCertificates/PhaseLeast.lean) |
| Section 5, exact checks on 96 annotated comparisons | [Enumeration, data and source credits](../../computations/clock-rounding/) |

Translation of a general mandatory pair to the origin and the clique interpretation are written reductions. The separate computation retains the earlier six-label witness as a regression check. The five-label result uses the formal proofs above. The measurement table is a sensitivity analysis of existing annotations. It does not validate field performance.

## Citation

Gürcan, Melikhan (2026). *Clock rounding and worst-case timing shifts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Identify the revision and credit the underlying data when reusing the computations.

Build with two pdfLaTeX passes and the AMS packages, geometry, TikZ and booktabs.
