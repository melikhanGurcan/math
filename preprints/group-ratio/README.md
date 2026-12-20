# The sharp increase in delay groups from one extra site

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Why can three labels give a factor of four?** Three ordinary labels form a triangle, with three sites in a single group. Add one late label and allow two missed paths per receiver. Requiring exactly three pulsing sites forces four groups when the catalogue must contain four sites. The paper gives both schedules explicitly.

The [companion paper](../group-counts/) determines the minimum number $g(M)$ of groups realizing a prescribed nonempty set of counts inside a central block. Here the target, label counts and budgets stay fixed. The two designs can choose different timings and graphs. For a fixed number $n\ge2$ of ordinary labels, the largest possible ratio $g(M+1)/g(M)$ is $n$ except at $n=3$, where it is four. Late labels are allowed in addition to the $n$ ordinary labels.

**How many new sites can we afford?** The updated result allows any positive increment. If the initial minimum is $a$, the worst possible new minimum after adding $h$ sites is $a(L(n)-1)+h$, where $L(3)=4$ and $L(n)=n$ otherwise. Keeping the threshold $t$ fixed gives a sharper answer from a single cutoff. For $n=18$, $t=9$ and $a=2$, six groups guarantee room for 21 additional sites. With 22 additional sites the worst minimum is seven.

If at least three labels must be covered by pairs, the sharp single-site ratio for a fixed $n$ is the integer part of $(2n+1)/3$, except at $n=5$ where it is four.

## Evidence

| Result | Verification |
|---|---|
| Per-group capacity | [GroupRatioSpare](../../lean/IntervalCertificates/GroupRatioSpare.lean) |
| Comparing successive optima | [GroupRatioCore](../../lean/IntervalCertificates/GroupRatioCore.lean) |
| Both ratio bounds for attained schedule minima | [GroupRatio](../../lean/IntervalCertificates/GroupRatio.lean) |
| Attainment of the largest ratio at every ordinary label count | [GroupRatioSharp](../../lean/IntervalCertificates/GroupRatioSharp.lean) |
| Characterization of all cases of equality | [GroupEquality](../../lean/IntervalCertificates/GroupEquality.lean) and [finite checks](../../computations/group-ratio/) |
| Arbitrary positive increments | [GroupHorizonSharp](../../lean/IntervalCertificates/GroupHorizonSharp.lean) |
| Exact restricted ratio | [GroupRestricted](../../lean/IntervalCertificates/GroupRestricted.lean) and [GroupRestrictedLimit](../../lean/IntervalCertificates/GroupRestrictedLimit.lean) |
| Sharp growth at fixed threshold and initial cost | [GroupFixedEnvelopeSharp](../../lean/IntervalCertificates/GroupFixedEnvelopeSharp.lean) |
| One cutoff and the inverse guarantee | [GroupRestrictedSearch](../../lean/IntervalCertificates/GroupRestrictedSearch.lean) and [GroupAllowance](../../lean/IntervalCertificates/GroupAllowance.lean) |

The results concern a synthetic separated model. They do not address field performance or identify people.

## Citation

Gürcan, Melikhan (2026). *The sharp increase in delay groups from one extra site*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on the source with the AMS packages, booktabs, geometry and TikZ installed.
