# Clock rounding and worst-case timing shifts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How many phases must we test when two clocks round independently?** For a fixed set of n labels, at most n squared phase pairs suffice. Each pair can be written directly from two observed times. In a second problem, fixing the labels before learning both clock phases costs at most half a sample of extra radius. An example with six labels attains the bound.

[Increment extremum](../../lean/IntervalCertificates/PhaseExtremum.lean) · [Robust criterion](../../lean/IntervalCertificates/PhaseCriterion.lean) · [Error bounds](../../lean/IntervalCertificates/PhaseBounds.lean) · [Exact enumeration and data](../../computations/clock-rounding/)

The Lean proofs assume an integer-valued function within half a sample of each input, taking even values at ties. The adaptive-selection bound is a written theorem. The counts for the 96 annotated comparisons are exact computations on the given inputs.

## Citation

Gürcan, Melikhan (2026). *Clock rounding and worst-case timing shifts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Identify the revision and credit the underlying data when reusing the computations.

Build with two pdfLaTeX passes and the AMS packages, geometry, TikZ and booktabs.
