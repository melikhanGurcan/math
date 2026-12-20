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

## A common clock shift

For one centre $z$, take two families of closed intervals. An index in the first family requires $z$ in its interval. An index in the second requires $z-c$ in its interval, with $L \le c \le U$. If every pair can be served under some allowed shift, then all indices can be served under one shift. Sections 6 and 7 give the proof and a maximum-coverage sweep using $O(N\log(N+1))$ comparisons and $O(N)$ space.

The same pair test applies to any two coefficients of a bounded affine time parameter after subtracting a common shift. For **any three distinct coefficients**, any nontrivial closed bounded parameter range and any common nonnegative radius, some triple passes every pair test while admitting no joint hit. For instance, take the times $0,x,2-x$ for $0\le x\le2$ at radius $1/4$.

## Which triples must be checked?

Allow any number of slopes. Row $i$ requires $a_i+s_i c \le z \le b_i+s_i c$ on the same clock interval. Widths may differ or vanish. Assume every pair fits somewhere. For $s_p<s_q$ the lower endpoint of row $p$ and the upper endpoint of row $q$ impose the lower bound $(a_p-b_q)/(s_q-s_p)$ on $c$. Let $x$ be the largest of these bounds and $L$.

If $x=L$, the rows fit there. Otherwise take **any one pair** attaining $x$. Its crossing fixes the centre at that clock. All rows with slopes between the two slopes fit automatically. Each remaining row either fits there or gives a minimal three-row conflict with the chosen pair. If all pass, $x$ is the earliest feasible clock. The classical planar Helly theorem gives the size bound. Section 8 specifies which pair can be reused.

Sections 9 and 10 compute $x$ by scanning the rows in slope order. After sorting, the scan uses a linear number of arithmetic operations. With $g\ge2$ distinct slopes it raises the clock at most $2g-3$ times. A family of positive equal-width intervals attains this count for every such $g$. The count concerns this particular scan.

## Evidence

| Result | Verification |
|---|---|
| Individual minima and common centres | [SharedCenter](../../lean/IntervalCertificates/SharedCenter.lean) proves the equivalence with the pooled minimum and the finite subset criterion. |
| Loss bound for two receivers with equal radii | [SharedCenterBound](../../lean/IntervalCertificates/SharedCenterBound.lean) uses two adjacent multiples of the window allowance. |
| Any finite number of receivers | [SharedCenterRows](../../lean/IntervalCertificates/SharedCenterRows.lean) proves the combinatorial selection and balanced upper estimates. [SharedCenterSharp](../../lean/IntervalCertificates/SharedCenterSharp.lean) realizes all intermediate scores for at least two centres. [SharedCenterPooling](../../lean/IntervalCertificates/SharedCenterPooling.lean) gives a general lower guarantee. [SharedCenterPoint](../../lean/IntervalCertificates/SharedCenterPoint.lean) handles two zero radii and one centre in a histogram model. |
| Mixed radii, one centre | [SharedMixProfile](../../lean/IntervalCertificates/SharedMixProfile.lean), [SharedMixRow](../../lean/IntervalCertificates/SharedMixRow.lean) and [SharedMixSpectrum](../../lean/IntervalCertificates/SharedMixSpectrum.lean) prove the exact equivalence for freely chosen indexed real times. At most one positive-width row needs to split its main arrivals across the two negative locations. |
| Common shift | [SharedMixClock](../../lean/IntervalCertificates/SharedMixClock.lean) proves the two-family test and endpoint reduction. [SharedMixBoundary](../../lean/IntervalCertificates/SharedMixBoundary.lean) proves the obstruction on a centred parameter interval. The change of variables, sweep and comparison count have written proofs. [Finite checks](../../computations/shared-centers/mixed.py) test the separate implementation. |
| Arbitrary slopes | [SharedTriple](../../lean/IntervalCertificates/SharedTriple.lean), [SharedTriplePivot](../../lean/IntervalCertificates/SharedTriplePivot.lean) and [SharedTripleScan](../../lean/IntervalCertificates/SharedTripleScan.lean) prove the clock bound, triple test, fixed pair rule, earliest witness, line deletion rules and the two increases in the example family. |
| Scan | The full deque invariant, operation count and sharp bound have written proofs. The [exact scan](../../computations/shared-centers/triples.py) is checked against independent event enumeration on finite cases. |
| Separate drop quotas | [SharedCenterQuota](../../lean/IntervalCertificates/SharedCenterQuota.lean) proves the recurrence for two arbitrary families of closed intervals. |
| A common wall | [SharedCenterWall](../../lean/IntervalCertificates/SharedCenterWall.lean) checks the one-site obstruction and the successful individual placements. |
| Calculations | [Reproducible examples and enumeration](../../computations/shared-centers/) use exact integer and rational arithmetic. The implementation is separate from the Lean proofs. |

The common coordinate and shared placement are modelling assumptions. Physical constraints may rule out the extremal constructions. The paper uses synthetic data.

## Citation

Gürcan, Melikhan (2026). *The cost of sharing hidden time windows*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX with the AMS packages, booktabs, geometry and TikZ.
