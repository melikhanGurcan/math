# Two forbidden counts determine local acoustic capacity

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye\
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)\
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)\
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How many missing source counts must be considered when adding sites?** Once two graph profiles are available, at most two counts decide every trial size in a delay group. The same two counts suffice for all sizes. If an increase is impossible, a single count can explain the failure at that size and all larger sizes. The count need not be the same across groups.

For example, take six ordinary labels, seven required hits, three permitted single hits and all pairs available. To keep the set of source counts within `{6, 7}`, the group can hold five sites when the overall site count is seven. When the total reaches ten, the group can hold at most four sites. The limiting forbidden count changes from five to eight.

## Results and evidence

| Question | Paper and proof |
|---|---|
| Which missing count prevents growth? | Section 2 and [GroupMaskSingle](../../lean/IntervalCertificates/GroupMaskSingle.lean) give a common forbidden count for all larger permitted graphs. |
| How do two tests work for all sizes? | Section 3 and [GroupCross](../../lean/IntervalCertificates/GroupCross.lean) use the last forbidden count on the decreasing side of a crossing and the first on the increasing side. |
| Can the input tables avoid a search over all permitted edge subsets? | Sections 4 and 5 apply the Tutte–Berge formula, subset recurrence and set partitioning by inclusion and exclusion. These are written arguments with [separate computational tests](../../computations/masked-capacity/). |
| How can one check a capacity certificate? | Section 6 uses [small conflicts](../../lean/IntervalCertificates/GroupMask.lean), [the first omitted edge](../../lean/IntervalCertificates/GroupMaskSearch.lean) and [upper bounds](../../lean/IntervalCertificates/GroupMaskBound.lean). |
| What about multiple delay groups? | The [installed layout test](../anchored-sites/) combines the local capacities and checks the original mandatory graphs at the proposed total. |

The formal proofs concern the mathematical predicates. The implementation, dynamic programming cost estimates and numerical comparisons have separate checks. The two-count result concerns a single slot and fixed target. It does not assert that two counts describe every candidate graph or that finding the profiles is easy. The model uses separated synthetic schedules.

## Citation

Gürcan, Melikhan (2026). *Two forbidden counts determine local acoustic capacity*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on `paper.tex` using the AMS packages, geometry, booktabs and TikZ.
