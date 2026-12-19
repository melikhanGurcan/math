# Source counts with hidden acoustic peaks

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**What does one missing peak cost?** If five direct arrivals coincide, losing their merged peak conceals five paths. The [individual loss model](../imperfect-peaks/) would charge five drops for the same event.

## Two location models

With a catalogue of possible labels and separated delay groups, required labels are the union $R$ of the two displays. A label shown on one side only consumes one allowance on the other side. Each viable group contributes one interval of site counts. Its first count is $|R|-\nu_R$, where $\nu_R$ is the largest number of disjoint pairs wholly in $R$. Hidden labels affect viability and the upper endpoint. Taking the union across groups can leave gaps. The six-label example gives exactly three or five sites even when the two receivers lose different peaks.

With unrestricted real centres, one can cover a missing echo outside the original catalogue. Section 4 gives a one-site example that the catalogue rejects. Both models use the same wall, relative clock and emissions across receivers.

For fixed predicted arrivals, remove all paths hitting a displayed window. Let $D_h$ be the least number of individual drops needed after optimally placing $h$ additional windows of equal width. Among all subsets $P$ of residual path indices, let $\omega(P)$ be the largest number of members of $P$ in one such window. Then

$$
D_h=\max_P \bigl(|P|-h\,\omega(P)\bigr).
$$

For times $0,0,3,3$ and one window of width two, a window at the first pair leaves two paths uncovered. Taking all four indices in the formula certifies that two drops are necessary. A search for one optimal price gives the value and a certifying subset in $O(m\log(m+1))$ operations for $m\ge1$ sorted residual times.

## Evidence

| Result | Verification |
|---|---|
| One interval per viable group | [HiddenCoverage](../../lean/IntervalCertificates/HiddenCoverage.lean) and [HiddenMasks](../../lean/IntervalCertificates/HiddenMasks.lean) prove the mask calculation, unequal allowances and common lower endpoint. |
| From real arrival times to the finite catalogue | [HiddenArrivals](../../lean/IntervalCertificates/HiddenArrivals.lean) proves the equivalence for separated schedules, including independent shifts smaller than the window radius. |
| Unknown real centres and individual losses | [HiddenResidual](../../lean/IntervalCertificates/HiddenResidual.lean) proves a leftmost recurrence and the separated-subset test after a common deletion. [HiddenContinuous](../../lean/IntervalCertificates/HiddenContinuous.lean) applies the test to both receivers. |
| Difference between the models | [HiddenComparison](../../lean/IntervalCertificates/HiddenComparison.lean) proves containment and a strict example with an isolated displayed label. |
| Mixed min-max identity and price search | Written proof in Section 5 and [exhaustive finite checks](../../computations/hidden-peaks/). The Lean proofs cover the recurrence and deletion criterion. |

The continuous calculation eliminates latent centres at fixed predicted times. The joint search over emissions, wall, clock and selected sites remains. All examples are synthetic. No field observations or claims about the number of people are involved.

## Citation

Gürcan, Melikhan (2026). *Source counts with hidden acoustic peaks*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on the source with the AMS packages, booktabs, geometry and TikZ installed.
