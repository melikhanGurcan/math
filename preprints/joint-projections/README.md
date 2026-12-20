# Joint prescription of all and minimal support counts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can every minimal support use at most two extra rows while some certificate uses six?** Yes. In the chain of [the companion paper](../support-languages/), the slope word `531631` has attainable counts 1 through 6 on all supports and 1 through 2 on inclusion-minimal supports. Six is the largest possible under that restriction. Requiring **exactly two** on each minimal support lowers the largest possible count to four.

For each fixed input, write $P$ for the set of counts on all supports and $Q$ for the set on minimal supports. A count records strictly positive extra rows. Minimality compares the entire labelled support. These are mathematical counts with no physical source interpretation.

## Results

If every member of $Q$ is at most $k$, all active extra rows lie within the final $3k$ positions. The bound is sharp for every positive $k$. To decide joint realizability over every positive length, test ordinary inputs of lengths 1 through $3k+2$ and inputs of length $3k$ whose initial pair is absent. Each digit takes one of seven possible values. At every fixed length from $3k+3$ onwards only the latter test is needed.

The [table](../../computations/joint-projections/) gives all forty possible pairs for $Q$ contained in the range 0 through 3. Thirty-six of them occur at each length from nine onwards. The remaining four contain zero and occur only on short chains.

## When do the pairs stabilize?

The appendix extends the count to $1\le k\le 8$. At eight, 5,949 pairs occur over positive lengths. Of these, 5,945 occur at every length from 24 onwards. The set of pairs stabilizes exactly at $3k$ in these eight cases. Whether the same holds for larger bounds remains open here.

A separate proposition in the appendix holds **without a bound on $Q$**. Every attainable pair without zero in $P$ occurs at every length from its own first appearance. The proof checks a finite inclusion of full record sets from lengths seven to eight, then uses induction. The four exceptional pairs with zero in $P$ can only occur at lengths one and two.

## Evidence

The formal declarations below are in `IntervalCertificates.Pentagons.Projection.Joint`.

| Claim | Source |
|---|---|
| Real supports and finite paths with strict inclusion tested on visible labels | [transfer, finiteAt](../../lean/IntervalCertificates/JointPaths.lean) |
| Deleting an absent pair and a free step preserves both projections | [strip](../../lean/IntervalCertificates/JointStrip.lean) |
| Retaining a row in a minimal support and forcing a silent initial step | [retain, forceSilent](../../lean/IntervalCertificates/JointHorizon.lean) |
| Theorem 1, localization and factor three | [finalSegment, realWidth](../../lean/IntervalCertificates/JointWidth.lean) |
| Theorem 1, both maxima attained simultaneously | [thinBlock](../../lean/IntervalCertificates/JointBlocks.lean) and [sharpWidth](../../lean/IntervalCertificates/JointSharp.lean) |
| Theorem 1, every intermediate count for the extremal word | Additional written argument on page 2 and [exact examples](../../computations/joint-projections/check.py) |
| Theorem 2, decision at unrestricted and fixed lengths | [jointIff, stableTest](../../lean/IntervalCertificates/JointBound.lean) |
| Boolean decision for finite targets with a valid upper bound on $Q$ | [testIff](../../lean/IntervalCertificates/JointDecision.lean) |
| Section 4, classification for $k=3$ | Separate [finite calculation](../../computations/joint-projections/expected.json) using merged path records |
| Appendix, persistence and counts through eight | [Python calculation](../../computations/joint-projections/growth.py) and [aggregate results](../../computations/joint-projections/growth.json) |

The direct Lean test enumerates finite trajectories. The faster Python calculation uses a different method. The Lean theorem does not verify the Python implementation. Neither the length cutoff nor the cost of the decision procedure is claimed optimal.

## Citation

Gürcan, Melikhan (2026). *Joint prescription of all and minimal support counts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the PDF with two passes of pdfLaTeX on `paper.tex` with the AMS packages, geometry, booktabs and TikZ available.
