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

For directed networks with positive lengths the written argument in Sections 4–5 counts **distinct edge unions** of shortest paths. Two diamonds in series have four shortest paths, fifteen nonempty families of paths and nine distinct unions. The number of such unions is always odd under the stated assumptions.

## Formal scope

The Lean declarations in `IntervalCertificates.Axis.DelayBox.Count.Clock` cover Section 3, including all positive numbers of parallel paths, arbitrary real splits of their common radius coefficient, and all admissible shifted boxes with positive displacement. The general network extension in Sections 4–5 has a written proof and finite checks. It is outside this Lean formalization.

| Claim | Source |
|---|---|
| Elimination of intermediate potentials and balanced flow | [ClockEdges](../../lean/IntervalCertificates/ClockEdges.lean) |
| Correspondence between flow supports and original labels | [ClockChoices](../../lean/IntervalCertificates/ClockChoices.lean) |
| Exact formula for a fixed box | [ClockCount](../../lean/IntervalCertificates/ClockCount.lean) |
| All attainable exponent pairs and rational witnesses | [ClockSpectrum](../../lean/IntervalCertificates/ClockSpectrum.lean) |
| Number of distinct counts and the two largest | [ClockExtrema](../../lean/IntervalCertificates/ClockExtrema.lean) |
| Projection and dual compression in the original six coordinates | [ClockSystem](../../lean/IntervalCertificates/ClockSystem.lean) |
| Full edge labels, exact count and spectrum | [ClockLabels](../../lean/IntervalCertificates/ClockLabels.lean) |

[Exact computations](../../computations/clock-paths/) cover 23 rational choices, cases with shared edges or cycles and every forward-edge graph on five ordered vertices. The model is synthetic. No field performance is claimed.

## Citation

Gürcan, Melikhan (2026). *Counting optimal supports after clock-path expansion*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the PDF with two passes of pdfLaTeX on `paper.tex` using AMS packages, geometry, booktabs and TikZ.
