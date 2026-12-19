# Gaps in seven-block certificate supports

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How can a certificate use one or three extra rows and never two?** In a seven-block example all normalized certificates form a triangle. Only one vertex uses a single extra row. Every other point uses three. This note extends the [first gap example](../support-languages/) to a range of real slopes and determines when the gap occurs under two pairs of inequalities. A separate finite calculation treats all seven-block words.

## Verification map

The formal declarations belong to `IntervalCertificates.Pentagons.Gap`. A minimal support here is minimal under inclusion of all row labels before projecting onto extra rows.

| Statement | Evidence |
|---|---|
| Two-block identity and the entire normalized triangle | [GapShape](../../lean/IntervalCertificates/GapShape.lean) · `barrier`, `triangle` |
| Inclusion and classification by three distinguished labels | [GapSupports](../../lean/IntervalCertificates/GapSupports.lean) · `encodeOrder`, `normalSupportIff`, `minimalSupportIff` |
| Seven supports, three minimal, both spectra equal to {1, 3} | [GapProjection](../../lean/IntervalCertificates/GapProjection.lean) · `exactExample`, `allAndMinimal` |
| Theorem 1, allowed extra-row patterns for real slopes under two barriers | [GapConditions](../../lean/IntervalCertificates/GapConditions.lean) · `patterns` |
| Theorem 1, witnesses, complete count criteria and gap equivalence | [GapClassification](../../lean/IntervalCertificates/GapClassification.lean) · `minimalCountIff`, `countIff`, `projectionEquality`, `gapIff` |
| Sections 4–5, all seven-block words and their gapped projections | Written reduction with [finite calculations](../../computations/seven-block-gaps/) |

The last calculation finds 6,256 gapped words among 823,543 using seven cells everywhere. Merging the three middle final cells gives 3,468 among 588,245. These are counts of cell products. Run the extended calculation to check the joint table of maxima for all gapped words. The projection measures positive extra-row multipliers in the specified linear system. No physical source interpretation is assumed.

## Citation

Gürcan, Melikhan (2026). *Gaps in seven-block certificate supports*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the article with two passes of pdfLaTeX on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
