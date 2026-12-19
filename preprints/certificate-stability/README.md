# Certificate supports under perturbation and conditioning

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 19 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**A certificate may change every weight while keeping exactly the same rows.** In seven blocks, a rational perturbation changes all 636 minimal vectors. Each retains its support. Theorem 1 characterizes the precise region of persistence for arbitrary chain length and independent real slopes.

| Claim | How to check it |
|---|---|
| Exact open region for all supports | [Lean](../../lean/IntervalCertificates/AllSupports.lean) and [counts by size](../../lean/IntervalCertificates/Stability.lean) |
| Seven local cells and a coarser terminal partition | [Lean proof in the companion work](../../lean/IntervalCertificates/SharpCells.lean) and [rational checks](../../computations/coefficient-stability/) |
| Exact interval for the active rows and failure of a projected triple | [Lean](../../lean/IntervalCertificates/Conditioning.lean) |
| Five triples inside the interval, endpoint counts and direct-selection obstruction | [Written proof and exact checks](../../computations/conditioned-delay/) |

The interval model is synthetic. The exact fixed coordinates are constructed witnesses. The calculations establish no physical sensor accuracy or field performance. The distribution of supports represents a mathematical property of a matrix.

## Citation

Gürcan, Melikhan (2026). *Certificate supports under perturbation and conditioning*. Research draft, Dizzy Audio Yazılım A.Ş., 19 December 2026. Include the revision identifier used.

Build the paper with two passes of pdfLaTeX on `paper.tex` using a standard TeX Live installation with TikZ and the AMS packages.
