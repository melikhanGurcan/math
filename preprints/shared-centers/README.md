# The cost of sharing hidden time windows

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can two receivers attain their individual optima with the same hidden windows?** A single site suffices for disagreement. At one receiver a visible window accounts for the direct path. At the other it accounts for the echo. The two remaining arrivals can be too far apart for one hidden window, even after varying the common wall, clock and emission.

Fix the predicted times. Each receiver retains its own indexed arrivals after visible hits have been removed. Under a common radius, the [one-record identity](../hidden-peaks/) applied to the pooled indices gives a subset test for simultaneous optimality. With separate drop quotas above those optima, even testing every nonnegative weighted sum can give a false positive. The paper gives a four-index example and an exact recurrence for arbitrary closed intervals of allowed centres.

## How much coverage can be lost?

Receiver $i$ can cover $W_i$ indices using up to $h\ge1$ centres on its own. Put $L=h\lfloor\max_i W_i/h\rfloor$. Sharing the centres guarantees at least

$$
F=L+\min\left(h,\sum_i\max(0,W_i-L)\right)
$$

hits in total. This guarantee is sharp for freely chosen real arrival times, keeping the record sizes, the individual coverages and the radii fixed. For $h\ge 2$, even when all radii vanish, every integer loss between $0$ and $\sum_i W_i-F$ occurs. For two records with five hits each, two windows and positive radii, this gives the five losses from zero through four. With just one centre, two or more zero radii can create gaps. Section 5 describes exactly which losses are possible.

## Evidence

| Result | Verification |
|---|---|
| Individual minima and common centres | [SharedCenter](../../lean/IntervalCertificates/SharedCenter.lean) proves the equivalence with the pooled minimum and the finite subset criterion. |
| Loss bound for two receivers with equal radii | [SharedCenterBound](../../lean/IntervalCertificates/SharedCenterBound.lean) uses two adjacent multiples of the window allowance. |
| Any finite number of receivers | [SharedCenterRows](../../lean/IntervalCertificates/SharedCenterRows.lean) proves the combinatorial selection and balanced upper estimates. [SharedCenterSharp](../../lean/IntervalCertificates/SharedCenterSharp.lean) realizes all intermediate scores for at least two centres. [SharedCenterPooling](../../lean/IntervalCertificates/SharedCenterPooling.lean) gives a general lower guarantee. [SharedCenterPoint](../../lean/IntervalCertificates/SharedCenterPoint.lean) handles two zero radii and one centre in a histogram model. The mixed one-centre extension is a written proof. |
| Separate drop quotas | [SharedCenterQuota](../../lean/IntervalCertificates/SharedCenterQuota.lean) proves the recurrence for two arbitrary families of closed intervals. |
| A common wall | [SharedCenterWall](../../lean/IntervalCertificates/SharedCenterWall.lean) checks the one-site obstruction and the successful individual placements. |
| Calculations | [Reproducible examples and enumeration](../../computations/shared-centers/) use integer arithmetic. The implementation is separate from the Lean proofs. |

The common coordinate and shared placement are modelling assumptions. Physical constraints may rule out the extremal constructions. The paper uses synthetic data.

## Citation

Gürcan, Melikhan (2026). *The cost of sharing hidden time windows*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX with the AMS packages, booktabs, geometry and TikZ.
