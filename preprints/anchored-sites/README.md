# Adding pulse sites without moving the original layout

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can we add a new site without changing the possible numbers of sources?** A two-site catalogue can fail with the next addition, even with unlimited empty slots. A formerly inactive group can also become an obstruction after several additions.

| Question | Result and proof |
|---|---|
| Can a given schedule grow using reserved slots? | Sections 1–3 give a first forbidden count and a capacity test. [Anchored schedule](../../lean/IntervalCertificates/GroupAnchoredSchedule.lean) · [Examples](../../lean/IntervalCertificates/GroupAnchoredExamples.lean) |
| What should be reserved in advance? | Section 4 shows that the extra cost over final redesign is zero or one group. [Two stages](../../lean/IntervalCertificates/GroupAnchoredStages.lean) · [Rounding](../../lean/IntervalCertificates/GroupAnchoredCost.lean) |
| Can sites also be added to occupied groups? | Section 5 gives an exact test for arbitrary allowed edge sets. Every prefix of a successful insertion order works. [Graph extension](../../lean/IntervalCertificates/GroupFill.lean) |
| Can one accept any edge that works now? | Section 6 proves an unbounded gap between a maximal choice and a maximum one. [Proof](../../lean/IntervalCertificates/GroupGreedy.lean) · [Finite checks](../../computations/anchored-sites/) |

The first two tests concern separated synthetic schedules with two receivers. The last two formal results work at the graph level. Site positions follow from the common schedule formula. These statements require no recordings. See [minimum group counts](../group-counts/) and [ratios under redesign](../group-ratio/).

## Citation

Gürcan, Melikhan (2026). *Adding pulse sites without moving the original layout*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX using AMS packages, geometry, booktabs and TikZ.
