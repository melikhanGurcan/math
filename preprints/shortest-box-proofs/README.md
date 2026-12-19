# Shortest optimality certificates for shifted boxes

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**A wider interval can make a shortest proof longer while leaving every optimal point unchanged.** In a synthetic delay model the same line segment attains the radius $41/14$ for all $h\ge1$. At $h=1$ a shortest proof needs three model rows and two box sides. For $h>1$ it needs four model rows and two sides.

This note revisits the [shifted boxes](../support-cells/) for positive displacement. It replaces a finite search for minimum sizes with an explicit description of all optimal multipliers. Three nonnegative mixture weights and four possible cancellations determine their supports. Exactly two normalized certificates minimize total size when the first two affine pieces tie for the maximum, including a three-way tie. Otherwise the shortest total certificate is unique.

## Evidence

All Lean declarations below belong to `IntervalCertificates.Axis.DelayBox`. The classification assumes the stated range of the original radius and a feasible, strictly positive displacement. It includes vanishing widths and the last feasible displacement.

| Result | Source |
|---|---|
| Feasibility and value | [shiftedEpigraph](../../lean/IntervalCertificates/ShiftedDelay.lean) and [shiftedDualMaximum](../../lean/IntervalCertificates/BoxDual.lean) |
| Complementary slackness and restriction to six model rows | [matchingTerms and shiftedFace](../../lean/IntervalCertificates/ShiftFace.lean) |
| Seven-term loss formula and decomposition | [coneScore, coneOptimalIff and coneDecomposition](../../lean/IntervalCertificates/ShiftCone.lean) |
| Both minimum sizes and the open region where four model rows are necessary | [minimumThree, minimumFour and fourthRegion](../../lean/IntervalCertificates/ShiftMinimum.lean) |
| All attaining multipliers and all shortest total certificates | [attainingIff, shortestIff, multipleShortestIff and simultaneousMinimum](../../lean/IntervalCertificates/AllShortest.lean) |
| Exact optimal segment and change in minimum sizes | [optimalSegment](../../lean/IntervalCertificates/OptimalSegment.lean) and [sizeJump and plateau](../../lean/IntervalCertificates/ShiftMinimum.lean) |
| Theorem 2. Reconstruction, label recovery and independent choices | [BoxCountFace](../../lean/IntervalCertificates/BoxCountFace.lean), [BoxCountLabels](../../lean/IntervalCertificates/BoxCountLabels.lean), [BoxCountPatterns](../../lean/IntervalCertificates/BoxCountPatterns.lean) |
| Support formula and sharp upper bound | [BoxCount](../../lean/IntervalCertificates/BoxCount.lean) and [80 exact checks](../../computations/optimal-box-supports/) |
| Theorem 3. The two largest counts, 56 and 48 | [Exact conditions and witnesses](../../lean/IntervalCertificates/BoxCountExtrema.lean) |
| All fourteen attainable counts | [BoxCountSpectrum](../../lean/IntervalCertificates/BoxCountSpectrum.lean) |

Theorem 2 includes nonminimal certificates and redundant pairs at zero cost. Theorem 3 determines every possible number of distinct supports. The count 56 occurs along one half-line of parameters. The count 48 occurs at a single tuple. The calculations concern a synthetic mathematical model.

## Citation

Gürcan, Melikhan (2026). *Shortest optimality certificates for shifted boxes*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, booktabs, geometry and TikZ.
