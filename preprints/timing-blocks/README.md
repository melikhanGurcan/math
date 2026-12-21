# Timing shifts and the shortest interval that can erase a contrast

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 21 December 2026 · Istanbul, Türkiye\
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

## A second change with a shared budget

If three consecutive offset cells touch in pairs, both individual jumps can have infimum zero. The same middle offset must serve them both. Theorem 5 gives the exact total variation threshold as the larger of the outer gap and the sum of consecutive gaps. Equality is possible only for a common point under the stated endpoint convention.

At 80 ms total variation, a second change lowered the minimum in all fourteen meeting and quota series with at least 60 retained seconds between cuts. In IS1004a with ten lags, a single change still gave 2713/10286 at the boundary. Offsets 430, 429.75 and 500 ms at cuts 36 and 243 attained 146/555. In the tested settings the one-change and two-change minima always agreed in sign. A five-position synthetic example changes from a positive minimum to a negative one.

[Sections 10–11](paper.pdf) · [Real threshold and share comparisons](../../lean/IntervalCertificates/PairedDouble.lean) · [Plan](../../computations/timing-blocks/double-plan.md) · [Calculations, units and checks](../../computations/timing-blocks/double.md)

## A certificate for every schedule

At zero offset all fourteen comparisons are positive. With up to two changes anywhere on the continuous offset interval, twelve remain positive for every schedule. ES2008a has both signs at both lag quotas, even at 100 ms total variation. The certificate uses eight linear scans. It succeeds on a synthetic case where no common threshold strictly separates the means, and fails on another even when its centre is optimized.

[Sections 12–14](paper.pdf) · [Plan](../../computations/timing-blocks/sign-plan.md) · [Bounds, examples and independent checks](../../computations/timing-blocks/sign.md) · [Lean](../../lean/IntervalCertificates/PairedSign.lean)

## Exact values for two changes

At ten lags the smallest contrast for ES2011a is 6629/37760 over all triples of offsets in the closed interval from −500 to 500 ms. Offsets −500, 210 and −500 ms at cuts 562 and 729 attain it. Four linear inequalities at three count ratios prove that no schedule does better.

The planned partitions certified ten of fourteen continuous minima. In an exploratory follow-up, splitting at a candidate's ratio and translating the centres separately on either side certified all fourteen. A four-position example shows why stationarity is insufficient. The data come from the same seven meetings and two lag quotas.

[Sections 15–19](paper.pdf) · [Plan](../../computations/timing-blocks/slice-plan.md) · [Reproduction and example certificate](../../computations/timing-blocks/slice.md) · [Count bounds](../../lean/IntervalCertificates/PairedSlice.lean) · [Optimality](../../lean/IntervalCertificates/PairedTilt.lean)

## Pair mixtures and the size of a certificate

For a finite family with positive counts, a target holds on all convex mixtures exactly when it holds on every pair segment. This is equivalent to a finite affine Bernstein certificate on the full ratio interval. Lifting the statistics to dimension three gives a bound of $6M-12$ pieces for $M\ge3$ rows. A rational family of $k+2$ rows requires exactly $2k$ affine pieces or $k+1$ pieces with fractional centres.

A separate search discovers minima from labels and scores. Of 27 previously unresolved synthetic cases, 25 have a global certificate and two require a split. A direct enumeration checks all 27 and all 724 defined profiles in an additional panel. There are no new recordings in this calculation.

[Sections 20–26](paper.pdf) · [Examples and reproduction](../../computations/timing-blocks/ratio.md) · [Pair criterion](../../lean/IntervalCertificates/PairedRatio.lean) · [Affine completeness](../../lean/IntervalCertificates/PairedRatioComplete.lean) · [Lower bounds](../../lean/IntervalCertificates/PairedRatioSize.lean) · [Attainment and exact counts](../../lean/IntervalCertificates/PairedRatioExact.lean)

## An endpoint changes the minimum

In the contact family, give both classes of the zero-contrast row the same mean $c$. For $k\ge1$ contacts strictly between one and two, let $t$ be the first contact and $\theta=1-((t-1)/(2-t))^2$. The minimum number of affine Bernstein pieces is $2k$ for $c\le\theta$ and $2k+1$ for $\theta<c\le1$. Fractional centres need $k+1$ throughout this range. Above one no certificate exists. The anchor and upper row already produce a mixture with negative contrast.

For example, at $t=4/3$ an increase from $0.750000$ to $0.750001$ forces an extra affine cut. For $M=k+2$ rows this family raises the worst-case lower bound to $2M-3$. The general upper bound remains $6M-12$ for $M\ge3$. The new examples are finite families with repeated count ratios.

[Sections 27–28](paper.pdf) · [Threshold checks](../../computations/timing-blocks/anchor.md) · [First positive piece](../../lean/IntervalCertificates/PairedEndpointLower.lean) · [Exact counts](../../lean/IntervalCertificates/PairedEndpointExact.lean) · [Switch identity](../../lean/IntervalCertificates/PairedEndpointSwitch.lean)

## Distinct count ratios

The same $2M-3$ lower bound holds with all $M$ ratios distinct. Replace each contact row by a suitable convex combination with the upper row. This preserves the exact affine and fractional minima. The supporting-pair routine can now return four pieces on a three-row instance whose optimum is two.

[Section 29](paper.pdf) · [Moved rows](../../lean/IntervalCertificates/PairedEndpointShift.lean) · [Distinct ratios](../../lean/IntervalCertificates/PairedEndpointShiftExact.lean) · [Rational checks](../../computations/timing-blocks/distinct.py) · [Example and counts](../../computations/timing-blocks/distinct.json)

## The same positions in every row

Suppose the pooled score mean is constant and all mixtures meet the target. One line and at most one cut suffice for a positive target. A zero target needs one constant centre. For a negative target and $K$ distinct first-class shares, the sharp bound is $\max(1,\lfloor K/2\rfloor)$ pieces. These bounds apply to both affine and fractional Bernstein certificates.

The negative-case construction can skip all but the lower hull vertices. On one sign sequence, eight selected tight prefixes require four pieces. Admitting all 161 proper prefixes requires exactly five. The same analysis applies when the pooled mean is affine in the share, after subtracting its slope from the target.

[Sections 30–33](paper.pdf) · [Construction and synthetic checks](../../computations/timing-blocks/mean.md) · [Validity](../../lean/IntervalCertificates/PairedMeanValidity.lean) · [Sharp counts](../../lean/IntervalCertificates/PairedMeanSharp.lean) · [All prefixes](../../lean/IntervalCertificates/PairedMeanSigns.lean)
