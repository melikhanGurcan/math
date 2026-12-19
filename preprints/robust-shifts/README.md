# Shared timing shifts under peak selection and rounding

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**What does a two-sample tolerance mean after rounding?** When seven timing differences must share one displacement, 3 of 96 rows fit at the supplied precision. Rounding the differences admits 10. A rounded pass at radius two guarantees an original pass at radius 2.25. The pair −0.5 and 8.5 attains the loss when half-sample ties go to even integers.

A separate sweep of 151,320 window and response-block combinations asks how much it costs to fix a displacement before selecting a peak window. In room D, for windows at least 48 samples wide, a radius of 347 works when the shift can be refitted. A common shift across the same windows requires 357.

## Evidence

- [Mandatory groups and a retention quota](../../lean/IntervalCertificates/ShiftConsensus.lean) give a finite endpoint criterion. For a single lag per group the optimal radius is one quarter of the best feasible lag span.
- [Fixed shifts](../../lean/IntervalCertificates/ShiftRobust.lean) reduce multiple lags to one band per group. The paper gives a written order-statistic argument for the minimum radius.
- [Rounding](../../lean/IntervalCertificates/ShiftRounding.lean) proves a conditional monotonicity result, the quarter-sample converse and a tight pair. The identification of nearest-even rounding with the hypotheses is written.
- [Data and code](../../computations/robust-shifts/) provide the provenance, exact rational differences, peak ranks and two tables. Extraction and empirical counts are computational checks. No field detection claim is made.

## Citation

Gürcan, Melikhan (2026). *Shared timing shifts under peak selection and rounding*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used. Cite the underlying data separately when reusing the features.

Build with two passes of pdfLaTeX with AMS packages, booktabs, geometry and TikZ installed.
