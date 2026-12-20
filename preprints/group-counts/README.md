# How many delay groups realize a prescribed set of source counts?

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**One extra site can force arbitrarily many additional delay groups.** For example, take eight observation windows per receiver, allow four missed arrivals and require every window to be occupied. If seven is to be the only possible source count, one delay group suffices at seven sites. Eight sites require at least three groups. The comparison allows a fresh choice of all sites and times at each size.

Theorem 1 extends [the earlier group formula](../isolated-windows/) to all feasible site totals and all nonempty targets inside $[D+\lceil t/2\rceil,B-1]$ with $2\le t\le n$. Here $B$ is the required number of occupied labels after the spurious-window allowance, $D$ the drop allowance and $t=B-D$. A group can use many sites without adding counts when its first feasible count exceeds the cap. A final run already ending at the cap can also absorb extra sites. The paper computes both capacities.

## Evidence

| Result | Verification |
|---|---|
| Forbidden count and individual group bounds | [GroupBarrier](../../lean/IntervalCertificates/GroupBarrier.lean) |
| Accounting for distinct right endpoints | [GroupLower](../../lean/IntervalCertificates/GroupLower.lean) |
| Allocation and exact group criterion | [GroupUpper](../../lean/IntervalCertificates/GroupUpper.lean) and [GroupOptimum](../../lean/IntervalCertificates/GroupOptimum.lean) |
| Fixed group count and arrival schedules | [GroupSchedule](../../lean/IntervalCertificates/GroupSchedule.lean) |
| Jump from one to $n$ groups for $t=2$ | [GroupJump](../../lean/IntervalCertificates/GroupJump.lean) proves this for every $n\ge2$ and every allowed shift without the two extremal graph hypotheses. |
| Upper bound on group size | [GroupBound](../../lean/IntervalCertificates/GroupBound.lean) combines the clique bound with the [direct matching proof](../../lean/IntervalCertificates/GroupCharge.lean) |
| Graphs at every required size | [GroupSupply](../../lean/IntervalCertificates/GroupSupply.lean) proves the constructions, including intermediate edge counts and surplus sites. |
| Theorem 1 | [GroupComplete](../../lean/IntervalCertificates/GroupComplete.lean) proves the exact criterion and the attained minimum for the arrival model. |

The earlier Lean reduction took two graph hypotheses. Both now have Lean proofs. In the namespace `IntervalCertificates.Acoustic.Capacity`, `scheduleExact` proves that a separated schedule exists at a prescribed group count exactly when the count meets the formula. This includes the impossibility of zero groups. The theorem `exactMinimum` proves attainment and minimality. Both apply to any allowed perturbation under the stated label, target and site assumptions.

Section 4 gives a proof of the extremal bound using the Tutte–Berge formula. Sections 7–8 give a second proof using local changes to a matching. The latter is the proof formalized in Lean. Section 9 shows why an arbitrary maximum matching can violate one of the degree inequalities. [Finite checks](../../computations/group-counts/) test the formula and the [matching argument](../../computations/group-counts/direct.py) separately.

The graph bound is related to the work of [Shi and Ma](https://doi.org/10.1016/j.amc.2023.128295). Scientific priority remains open.

The result concerns a separated model with synthetic window timings. It gives no estimate of the number of people in any real environment.

## Citation

Gürcan, Melikhan (2026). *How many delay groups realize a prescribed set of source counts?* Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on the source with the AMS packages, booktabs, geometry and TikZ installed.
