# Timing shifts and the shortest interval that can erase a contrast

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How local can a damaging label error be?** For a three-valued paired score, two minima of cell counts give the largest possible reduction in a class sum inside any specified interval. A linear scan then gives the shortest interval whose relabeling can erase the sign. This adversary preserves class sizes and leaves excluded seconds unchanged.

In ES2011a the shortest interval is 139 seconds at the original alignment. Only this meeting supplied all three channels from 16 new candidates. The planned three-room comparison could not be completed. A separate exploratory analysis of six earlier meetings finds two disjoint ranges of timing shifts where one meeting loses its positive sign.

[Acquisition record and reproduction](../../computations/timing-blocks/) · [Fixed plan](../../computations/timing-blocks/plan.md) · [Exact table theorem](../../lean/IntervalCertificates/PairedInterval.lean) · [Earlier study](../microphone-pairs/)

## Limited swaps and a change in timing

On the same ES2011a data at nominal alignment, 38 exchanges suffice within 139 seconds. Limiting the budget to 37 requires at least 141 seconds. In a synthetic example, switching once between two alignments can reverse the sign even when both alignments separately have positive contrasts. Four positions are necessary and sufficient in the stated model.

[Swap budget](../../lean/IntervalCertificates/PairedBudget.lean) · [Span tradeoff](../../lean/IntervalCertificates/PairedTradeoff.lean) · [Single switch](../../lean/IntervalCertificates/PairedJump.lean) · [Further calculations](../../computations/timing-blocks/robustness.md) · [Retry plan](../../computations/timing-blocks/retry.md)

The renewed attempt to obtain the 15 incomplete triples produced no additional complete meeting. Results about the seven previously available meetings are exploratory. No equal-room mean is reported for the new cohort.

## How small a change can matter?

With one change allowed between two offsets, thirteen of fourteen earlier meeting and quota combinations show a lower minimum at every positive jump budget than at zero. IS1004a at ten lags is the exception. Its first decrease requires **more than 80 ms**. In ES2011a at the same quota, the full unrestricted decrease is attained only above 840 ms. The signs of the minima remain unchanged. A third acquisition pass produced no additional complete meeting.

[Real budgets and exact ties](../../computations/timing-blocks/bounded.md) · [Third plan](../../computations/timing-blocks/bounded-plan.md) · [Results](../../computations/timing-blocks/bounded.json) · [Mask and endpoint proofs](../../lean/IntervalCertificates/PairedLimit.lean)

## Citation

Gürcan, Melikhan (2026). *Timing shifts and the shortest interval that can erase a contrast*. Research draft, Dizzy Audio Yazılım A.Ş. Include the revision identifier. The underlying AMI Consortium data and annotations are CC BY 4.0.

Use two passes of pdfLaTeX with AMS packages, geometry, TikZ and booktabs.
