# How much extra timing tolerance restores agreement?

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye\
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)\
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)\
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

Three predictions are $0$, $c+3/4$ and $2c$, with $-1\le c\le 1$. A common time within $1/4$ of each is impossible. How far would the windows have to expand? Expanding every radius by $1/8$ works. Expanding just the second takes $1/4$. Both amounts are optimal.

For finitely many observations with affine dependence on one bounded clock, the lower and upper bounds of a row expand at the same nonnegative rate. Zero rates keep observations fixed. A violated comparison can involve as few as one observation and needs at most three. A positive finite optimum has a checkable witness and an attaining comparison. If no finite expansion works, a comparison with zero rate explains why.

| Question | Evidence |
|---|---|
| How do the comparisons recover a clock and a common time? | Sections 2–3 and [eliminate](../../lean/IntervalCertificates/ClockRepair.lean) |
| Which comparison gives the exact radius or a permanent obstruction? | [weighted and radius](../../lean/IntervalCertificates/ClockRepairRadius.lean) |
| Which observations can resolve one obstruction? | Section 4 and [smallLine, blockers and branch](../../lean/IntervalCertificates/ClockRepairDelete.lean) |
| How were the finite results checked? | Section 5, [reproduction instructions](../../computations/clock-repair/) and [extended results](../../computations/clock-repair/full.json) |

The formal branching theorem treats feasibility at a proposed radius with a deletion budget. The optimization recursion and operation counts have written proofs. The examples are synthetic. The exact Python calculation is checked against separate elimination and exhaustive deletion on small instances. For the related fixed-tolerance problem see [shared centres](../shared-centers/).

## Citation

Gürcan, Melikhan (2026). *How much extra timing tolerance restores agreement?* Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, geometry, booktabs and TikZ.
