# Gaps in source counts from direct and reflected arrivals

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can three and five pulsing sites explain the same observations while four are impossible?** Yes. In a two-receiver model with one shared wall and a clock offset, six windows per receiver suffice. Fewer cannot produce a gap under the stated separation assumption. The constructed gap persists under independent shifts of all twelve centres by less than the window radius. Exactly three points in the closed twelve-dimensional cube fill the gap. Section 4.1 lists every four-site explanation.

Both receivers must have the same shifts $(1,-1,-1,s,-1,t)$ with $(s,t)$ equal to $(1,1)$, $(1,-1)$ or $(-1,1)$. The first pair gives two four-site explanations and each other pair gives one. Their common reflector coordinate is 212 and their relative clock offset is zero. Each selected site has a uniquely determined emission time once its assignment is fixed.

For $n$ well-separated windows per receiver, every subset of $\{\lceil n/2\rceil,\ldots,n-1\}$ occurs in some instance. The smallest $n$ permitting $r\ge1$ runs of consecutive counts is $4r-2$. For integer input a half-integer grid in twice the wall coordinate and the clock offset preserves feasible assignments. Preserving all feasible and infeasible mask choices together requires finer resolution in general.

## Evidence

| Result | Scope |
|---|---|
| Fixed-parameter covers and possible counts | [AcousticCover](../../lean/IntervalCertificates/AcousticCover.lean) proves extension, interpolation, capacity and cover reduction for abstract masks |
| Union of intervals, interruption bounds and early closure | [AcousticCounts](../../lean/IntervalCertificates/AcousticCounts.lean) |
| Theorem 1, separation of run starts | The reduction from separated arrival windows to pairs is written. [AcousticCounts](../../lean/IntervalCertificates/AcousticCounts.lean) proves the lower bound for two-label masks |
| Theorem 2, arbitrary prescribed sets and perturbation tolerance | Written construction with [finite checks](../../computations/acoustic-catalogues/) |
| Section 4.1, complete classification on the closed cube | [PeakData](../../lean/IntervalCertificates/PeakData.lean) defines arrival assignments and proves label identification. [PeakCover](../../lean/IntervalCertificates/PeakCover.lean) and [PeakBoundary](../../lean/IntervalCertificates/PeakBoundary.lean) restrict the possibilities. [PeakCounts](../../lean/IntervalCertificates/PeakCounts.lean) proves the count set for all twelve real shifts. [PeakWitness](../../lean/IntervalCertificates/PeakWitness.lean) recovers the four-site sets and times |
| Section 4, relaxing common parameters | Written examples with [exact computations](../../computations/acoustic-catalogues/check.py) |
| Section 5, emission elimination and grid transfer | [Arrival](../../lean/IntervalCertificates/Arrival.lean) gives the four timing tests. [ArrivalBands](../../lean/IntervalCertificates/ArrivalBands.lean) proves their reduction to strips. [ArrivalGrid](../../lean/IntervalCertificates/ArrivalGrid.lean) transfers assignments to half steps and signatures to quarter steps using [AcousticGrid](../../lean/IntervalCertificates/AcousticGrid.lean) |
| Section 6, universal denominator criterion | [ArrivalInterpolation](../../lean/IntervalCertificates/ArrivalInterpolation.lean) and [ArrivalDenominator](../../lean/IntervalCertificates/ArrivalDenominator.lean) prove sufficiency and necessity for simultaneous integer mask tests. [ArrivalCatalogues](../../lean/IntervalCertificates/ArrivalCatalogues.lean) proves the same criterion for valid physical catalogues. The [grid table](../../computations/signature-cells/) is computed separately |
| Section 7, partial reports | [Tables](../../computations/acoustic-catalogues/expected.json) and [calculation notes](../../computations/acoustic-catalogues/) |

The Lean grid results take the receiver separation to be one. An integral separation can be absorbed by translating the second receiver's centres. The denominator theorem preserves the answer to every single-site timing test at one common grid point, with a new emission time allowed for each test. The count of 98 signatures in the example comes from a separate finite enumeration.

A source is a selected candidate site emitting one pulse in this synthetic model. Counts do not refer to people. An empty count set means that no catalogue explanation fits the assumed forward model. Missing detections, scattering, attenuation and heterogeneous material are outside its scope. No field data were used.

## Citation

Gürcan, Melikhan (2026). *Gaps in source counts from direct and reflected arrivals*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
