# Gaps in source counts from direct and reflected arrivals

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can three and five pulsing sites explain the same observations while four are impossible?** Yes. In a two-receiver model with one shared wall and a clock offset, six windows per receiver suffice. Fewer cannot produce a gap under the stated separation assumption. The constructed gap persists under independent shifts of all twelve centres by less than the window radius. At the boundary, a shift can fill it.

For $n$ well-separated windows per receiver, every subset of $\{\lceil n/2\rceil,\ldots,n-1\}$ occurs in some instance. The smallest $n$ permitting $r\ge1$ runs of consecutive counts is $4r-2$. For integer input a half-integer grid in twice the wall coordinate and the clock offset preserves feasible assignments. Preserving all feasible and infeasible mask choices together requires finer resolution in general.

## Evidence

| Result | Scope |
|---|---|
| Fixed-parameter covers and possible counts | [AcousticCover](../../lean/IntervalCertificates/AcousticCover.lean) proves extension, interpolation, capacity and cover reduction for abstract masks |
| Union of intervals, interruption bounds and early closure | [AcousticCounts](../../lean/IntervalCertificates/AcousticCounts.lean) |
| Theorem 1, separation of run starts | The reduction from separated arrival windows to pairs is written. [AcousticCounts](../../lean/IntervalCertificates/AcousticCounts.lean) proves the lower bound for two-label masks |
| Theorem 2, arbitrary prescribed sets and perturbation tolerance | Written construction with [finite checks](../../computations/acoustic-catalogues/) |
| Sections 4 and 5, two parameter relaxations, exact half-grid reduction and sharp example | Written arguments and [two exact enumeration methods](../../computations/acoustic-catalogues/check.py) |
| Integral strip geometry in Sections 5 and 6 | [AcousticGrid](../../lean/IntervalCertificates/AcousticGrid.lean) proves preservation in one direction on the half grid and in both directions on the quarter grid. Derivation of the strips and the general denominator criterion are written. |
| Section 6, preservation of whole signatures | Written argument and [grid comparison](../../computations/signature-cells/) |
| Section 7, partial reports | [Tables](../../computations/acoustic-catalogues/expected.json) and [calculation notes](../../computations/acoustic-catalogues/) |

A source is a selected candidate site emitting one pulse in this synthetic model. Counts do not refer to people. An empty count set means that no catalogue explanation fits the assumed forward model. Missing detections, scattering, attenuation and heterogeneous material are outside its scope. No field data were used.

## Citation

Gürcan, Melikhan (2026). *Gaps in source counts from direct and reflected arrivals*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
