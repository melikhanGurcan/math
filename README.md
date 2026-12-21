# Mathematics

**Melikhan Gürcan** · Dizzy Audio Yazılım A.Ş. · Istanbul, Türkiye  
[Overview](overview.pdf) · [Manuscripts and proofs](CONTENTS.md) · [Reproduce the calculations](computations/verify.py) · [Lean 4](lean/) · [Citation](CITATION.cff) · [Licenses](LICENSE.md)

## AI-assisted mathematical research with checkable results

Melikhan Gürcan developed a **proprietary AI research architecture** at Dizzy Audio Yazılım A.Ş. to investigate mathematical questions arising from acoustic inverse problems. The system supported this work on sparse certificates in linear optimization. The formal proofs and exact calculations can be checked without access to it.

## Four questions from the latest revisions

**Can we shorten a proof by keeping the same observations?** If all rows keep the same scores, their pooled mean stays fixed. For a valid positive target, two affine pieces suffice. A negative target can require many more. In one sign sequence, eight selected boundaries require four pieces and all 161 proper prefixes require five. [See the construction](preprints/timing-blocks/) · [Exact counts](lean/IntervalCertificates/PairedMeanSigns.lean).

**Which pairs disappear one step earlier?** At length $3k-3$ with cap $k\ge4$, exactly $k-1$ stable pairs pass the width test but cannot occur. With $k=5$, 286 of the 290 eligible pairs occur. [Theorem 11](preprints/joint-projections/) uses a [finite language comparison](computations/joint-projections/early.py). Lean checks the [reduction](lean/IntervalCertificates/JointEarlyReduction.lean) conditional on that comparison.

**Do ties explain why a larger clock correction can take longer?** Even with distinct slopes and unique choices at the visited failures, seven rows suffice to give update counts of 4, 4 and 5. These counts persist under independent changes of up to $1/100$ in all 28 entries. [Interval calculation](computations/clock-repair/unique_box.py) · [A separate 13-row example in Lean](lean/IntervalCertificates/ClockUniqueCounts.lean) · [What the counts measure](preprints/clock-repair/).

**When is the price bound exact?** On a finite upward closed family, integer item charges at most one leave no gap at a feasible size floor. Larger charges can produce a gap even after rounding. [Sharp integer bounds](preprints/masked-capacity/) · [One positive charge](lean/IntervalCertificates/GroupIntUnit.lean) · [Cycle calculations](computations/masked-capacity/integer.py).

<details>
<summary>Earlier questions and examples</summary>

**Can two shortcuts cancel each other?** Two rules each repair the same clock in three updates. Taking the larger correction at each step needs 62 updates on the same 71 rows. In a whole family with $m+7$ rows it takes $m-2$ for every integer $m \ge 6$. The counts use a specified pivot order. [See the three routes](preprints/clock-repair/) · [Check the theorem](lean/IntervalCertificates/ClockRouteCounts.lean) · [Reproduce the counts](computations/clock-repair/routes.py).

**Can a change of one millionth force an extra piece?** With a single contact at $4/3$, increasing both anchor means from 0.750000 to 0.750001 forces a third affine piece. Two fractional pieces still work. [Explore the threshold](computations/timing-blocks/anchor.md) · [Distinct count ratios](lean/IntervalCertificates/PairedEndpointShiftExact.lean).

**How early can we read off a catalogue?** With minimal support counts capped at $k \ge 2$, a width test on the stable list gives the exact pairs from length $3k-2$ onward. At that length each qualifying pair has a common witness for both starts. [Read Theorem 10](preprints/joint-projections/) · [Check the proof](lean/IntervalCertificates/JointShortExact.lean).

**How far can a single price fall short?** In the [layout model of Sections 27–31](preprints/masked-capacity/), the gap divided by core size times the optional price cap has supremum $\varphi^{-5}$, about 0.09017. The denominator is independent of the optimum cost. A cycle approaches the bound. [Scalar inequality](lean/IntervalCertificates/GroupGapHeight.lean) · [Exact examples](computations/masked-capacity/runs.py).

**Can a larger correction take more steps?** Yes. In a family of [clock repair problems](preprints/clock-repair/), a rule that clears two batches at once needs $m-1$ updates. Clearing just the selected middle slope needs two. For $m=64$ the counts are 63 and 2. [Lean proof](lean/IntervalCertificates/ClockSplitSkipCounts.lean) · [Five-row example and timing data](computations/clock-repair/long-study.md).

**When can two schedules decide a question about all mixtures?** For a difference of two class means with positive counts, a proposed lower bound holds over the convex hull exactly when it holds on every segment between two schedules. A discrete family can meet the bound even if a mixture fails it. [Read the three-position example](computations/timing-blocks/ratio.md) · [Finite certificates](lean/IntervalCertificates/PairedRatioComplete.lean).

**Can every local source count survive a change of layout?** Consider three labels and a reference layout with one edge, with all pairs allowed and no edge compulsory. With a site cap of two and three required hits, allowing zero or one missed path separately gives one or two independent switches, respectively. Requiring the same switches to preserve the counts in both cases gives zero. The [interval result](preprints/masked-capacity/) gives the exact maximum even across a range of budgets and site totals. [Check the example](computations/masked-capacity/ranges-full.json).

**Can one price certify the cost of a layout?** On [five labels](preprints/masked-capacity/) the exact minimum cost at a four-edge floor is 9. The best single multiplier for that floor gives only 8. [Check the gap](lean/IntervalCertificates/GroupWeightGap.lean) · [Reproduce the calculations](computations/masked-capacity/weighted.py).

**How many times can a clock repair fail?** One method clears all comparisons with the same middle slope. With $g$ distinct slopes it needs at most $\max(g-2,0)$ failing middle-slope batches. Some examples need that many. [Proof and construction](preprints/clock-repair/) · [Comparison with linear programming](computations/clock-repair/lp-study.md). The stronger count bound does not guarantee a faster program.

**Can two layouts with the same matching size allow different numbers of sources?** Yes. In a star on four labels we can switch two edges independently while preserving the matching size. Under one hit requirement, switching even one edge changes the possible source counts. The paper now treats weighted switches and proves the matching certificate exists for all finite simple graphs in the model. [Read Sections 12–15](preprints/masked-capacity/) · [Check the matching proof](lean/IntervalCertificates/GroupBergeBarrier.lean) · [Inspect the two widths](computations/masked-capacity/intervals.py)

**Which clock comparisons can be skipped?** A tight pair can account for a whole group of triple comparisons. At every later failure its replacement must have a strictly smaller rate. This leads to a different exact algorithm with the same certificate reader. In the paired tests it lost on all 12 four-row inputs and won on all 12 at each of 16, 32 and 64 rows. [Proof and timing table](preprints/clock-repair/) · [Rate theorem](lean/IntervalCertificates/ClockRepairSpeed.lean) · [Paired data](computations/clock-repair/compare.json)

**Can we certify the smallest contrast?** In a separate follow-up we obtained matching lower and upper bounds in the [two-change timing study](computations/timing-blocks/slice.md) for fourteen related series on each of two domains. A lower bound alone would leave open whether a permissible schedule attains it.

**Can a timing contrast reverse sign?** In seven meetings at two lag quotas, 12 of 14 contrasts stay positive across the allowed schedules with up to two timing changes. For both quotas in ES2008a we give explicit schedules with opposite signs. The series are dependent. [Read the analysis](preprints/timing-blocks/) · [Check the margin](lean/IntervalCertificates/PairedSign.lean) · [See the schedules](computations/timing-blocks/sign.md)

**How much extra timing tolerance restores agreement?** Three windows can agree in pairs yet fail to share a common time. In the example below, expanding every radius by $1/8$ suffices. If only the middle window can grow it needs $1/4$. For any finite number of observations, at most three explain a positive minimum or rule out all finite expansions in this model. [Read the paper](preprints/clock-repair/) · [Check the exact radius](lean/IntervalCertificates/ClockRepairRadius.lean) · [Try the example](computations/clock-repair/)

**How many forbidden counts determine a local capacity?** At most two, once the graph profiles have been computed. The same two tests decide every proposed size of one delay group. In a six-label example, changing the total number of sites from seven to ten lowers the capacity of that group from five to four. [Read the paper](preprints/masked-capacity/) · [Check the crossing argument](lean/IntervalCertificates/GroupCross.lean) · [Run the calculations](computations/masked-capacity/)

**Can a fixed layout accept another site?** Two sites can already prevent adding a third, however many empty groups remain. Planning for a known increase in advance costs at most one group beyond redesign. In a different model allowing new edges in occupied groups, one choice stops after three additions while another allows ten. [Read the paper](preprints/anchored-sites/) · [Inspect the installation test](lean/IntervalCertificates/GroupAnchoredSchedule.lean) · [Check the unbounded gap](lean/IntervalCertificates/GroupGreedy.lean)

**At what chain length do support counts stabilize?** For a chain of pentagons, limit every inclusion-minimal support to at most $k$ designated rows. The pairs of count sets attainable at each length stop changing at exactly $3\max(1,k)$, including $k=0$. [Read the proof](preprints/joint-projections/) · [Check the onset theorem](lean/IntervalCertificates/JointTriple.lean)

**How many new sites will a group budget cover under redesign?** With 18 ordinary labels, threshold nine and two groups initially required, six groups suffice for every increase up to 21 sites in the separated model. Adding 22 can require seven groups. The same integer formula works for every allowed parameter choice. [Read Section 10](preprints/group-ratio/paper.pdf) · [Verify the inverse criterion](lean/IntervalCertificates/GroupAllowance.lean)

**What happens if receivers have to agree on hidden times?** Two receivers may each cover five arrivals using two windows and still have to discard four arrivals when the centres must agree. Four is the largest possible extra loss with those coverage counts. [Read the proof](preprints/shared-centers/) · [Inspect the wall example](lean/IntervalCertificates/SharedCenterWall.lean)

**How much can one extra candidate site change a design?** In the separated-window model the largest possible factor in the minimum number of delay groups is $n$ for $n$ ordinary labels, with one exception. For three labels the factor is four. Both the upper bound and designs attaining it are proved for the stated target class. [Read the theorem](preprints/group-ratio/paper.pdf) · [Check the bound](lean/IntervalCertificates/GroupRatio.lean) · [Check attainment](lean/IntervalCertificates/GroupRatioSharp.lean)

**Does the microphone effect repeat?** In six further meetings across three rooms, changing the second microphone increased compatibility more during marked overlap than during single-track activity. The mean contrast was 22.21 percentage points. In one meeting three exchanges of annotation labels could erase the sign. [Read the paired study](preprints/microphone-pairs/) · [Inspect the fixed plan](computations/microphone-pairs/plan.md) · [Reproduce the numbers](computations/microphone-pairs/)

**Do overlapping words rule out a common timing shift?** The answer depends on the microphones. In three recorded meetings, the fraction of seconds labelled as overlapping that pass a two-sample shift test changes from 21% on one pair to over 99% on another. The comparison uses the same seconds and ten correlation estimates per second from each pair. [Read the study](preprints/meeting-overlap/paper.pdf) · [Check the counts](computations/meeting-overlap/)

**Can three sources and five sources explain the same observations when four cannot?** Yes, in a synthetic model with one reflected arrival per source. Six time windows at each of two receivers suffice. The gap persists when each window centre moves by less than its radius. [Read the paper](preprints/acoustic-catalogues/paper.pdf) · [Check the example](computations/acoustic-catalogues/) · [Check the exact counts](lean/IntervalCertificates/PeakCounts.lean)

**What if one peak is unreliable?** A late seventh window changes the result. Allow one missed arrival per receiver and the possible counts are four and six. Allow one spurious window instead and they are three and five. The same observations can lead to disjoint conclusions. [Read the paper](preprints/imperfect-peaks/paper.pdf) · [Check the examples](computations/imperfect-peaks/)

**Can rounding change which timing records pass a test?** Yes. Requiring all seven arrival labels to fit a shared displacement with a two-sample adjustment radius admits 3 of 96 records at the supplied decimal precision. Rounding the lags to whole samples admits 10. [Read the paper](preprints/robust-shifts/paper.pdf) · [Inspect the records](computations/robust-shifts/rounding.json) · [Check the sharp bound](lean/IntervalCertificates/ShiftRounding.lean)

**Can a shortest proof get longer while every optimal solution stays the same?** Yes. With an upper allowance of one, three model inequalities suffice. Any larger allowance forces a fourth inequality, even though precisely the same line segment stays optimal. [Read the proof](preprints/shortest-box-proofs/paper.pdf) · [Check the optimum](lean/IntervalCertificates/OptimalSegment.lean) · [Check the jump](lean/IntervalCertificates/ShiftMinimum.lean)

**Which counts are possible?** In a seven-block chain, a designated group of rows can contribute one or three positive entries to a certificate, but never two. Every finite set of positive counts occurs for both all supports and inclusion-minimal supports on the same input. [Check the sharp length](lean/IntervalCertificates/PrescribedProjection.lean) · [Read the paper](preprints/support-languages/paper.pdf) · [Run the finite checks](computations/support-languages/)

**What changes when information is added to a model?** In a synthetic delay problem, fixing three variables leaves the optimal radius unchanged. Yet one shortest four-row proof becomes five distinct three-row proofs. Restoring a single variable invalidates one of them. [Read the four-page paper](preprints/certificate-stability/paper.pdf) · [Check the counterexample](lean/IntervalCertificates/Conditioning.lean) · [Inspect all five triples](computations/conditioned-delay/)

**What stays the same when coefficients vary?** Across an entire family of sparse linear systems, exactly the same certificate supports remain possible if and only if every designated slope exceeds one. In a seven-block example all 636 minimal vectors change while every support survives. [Formal theorem](lean/IntervalCertificates/AllSupports.lean) · [Exact examples](computations/coefficient-stability/) · [Proof map and citation](preprints/certificate-stability/)

</details>

## Reproduce the evidence

The [claim index](CONTENTS.md) separates the scope of each result. For example, the [support count](preprints/joint-projections/) has a formal recurrence, including a four-pair correction. Two implementations agree on all 15,694 persistent pairs at cap nine. The cap-nine evaluation remains a computation. The [evaluations for caps zero through two](lean/IntervalCertificates/JointSmallLengths.lean) cover all positive lengths in Lean. For every cap $k\ge2$, [two terminal pairs](lean/IntervalCertificates/JointTerminalExact.lean) account for all cases in which some support reaches $3k-1$ or more. At cap four there are [105 persistent pairs and 109 overall](lean/IntervalCertificates/JointLayersExact.lean). The last new pair first occurs at length twelve. [Check the finite evidence](computations/joint-projections/twelve.py). At cap three the [exact count](lean/IntervalCertificates/JointNineExact.lean) is 36 persistent pairs and 40 pairs overall. [Inspect shortest witnesses](computations/joint-projections/nine.json).

From the repository root use Python 3.11 or later. The 79 reference tables can be reproduced with the standard library. The [enumeration comparison](computations/clock-repair/compare.py) and the [LP study](computations/clock-repair/lp-study.md) use archived timings. Each timed answer in the LP panels can be checked exactly without SciPy. Fresh LP runs require SciPy. A fresh timing run can give different durations. Repeating the optional signal extraction requires the original recordings and the dependencies listed with each study. For the formal proofs use the [pinned Lean environment](lean/).

~~~sh
python3 -IB computations/verify.py
cd lean
lake build
lake env lean Audit.lean
~~~

The audit reports the axioms of 2,624 selected declarations. It does not measure how much of each paper has been formalized. The [catalogue](CONTENTS.md) distinguishes machine-checked results, written proofs and finite computations.

## Acoustic inverse problems

[**How much extra timing tolerance restores agreement?**](preprints/clock-repair/paper.pdf)

Consider the predictions $0$, $c+3/4$ and $2c$ for a clock variable between $-1$ and $1$. The middle prediction stays $3/4$ from the average of the others. With equal initial radii $1/4$, any common time at an extra radius $r$ requires $2(1/4+r)\ge 3/4$. At $r=1/8$, clock zero and time $3/8$ work. The paper treats unequal expansion rates, including zero, and asks which measurements can be removed to improve a fit.

[Article and citation](preprints/clock-repair/) · [Clock recovery](lean/IntervalCertificates/ClockRepair.lean) · [Observation removal](lean/IntervalCertificates/ClockRepairDelete.lean) · [Calculation](computations/clock-repair/)

[**Two forbidden counts determine local acoustic capacity**](preprints/masked-capacity/paper.pdf)

With installed pairs held fixed and a mask of allowed additions, a forbidden count can rule out every larger trial size. We give two ways to compute the required graph profiles and a separate search with checkable upper bounds. The programs include a comparison against direct enumeration on 402,392 small queries.

[Article and citation](preprints/masked-capacity/) · [Size tests](lean/IntervalCertificates/GroupCross.lean) · [Certified bounds](lean/IntervalCertificates/GroupMaskBound.lean) · [Calculation](computations/masked-capacity/)

[**Adding pulse sites without moving the original layout**](preprints/anchored-sites/paper.pdf)

The reserved slots of a fixed installation have a computable capacity. An initially silent group can become active at a later size and produce a forbidden count. The paper distinguishes this obstruction from the price of planning ahead.

[Article and citation](preprints/anchored-sites/) · [Two stages](lean/IntervalCertificates/GroupAnchoredStages.lean) · [Allowed edges](lean/IntervalCertificates/GroupFill.lean) · [Calculation](computations/anchored-sites/)

[**Gaps in source counts from direct and reflected arrivals**](preprints/acoustic-catalogues/paper.pdf)

Each active site contributes one pulse. The unknown reflecting wall and clock offset must fit all sites together. For fixed shared parameters, the possible counts form an integer interval whenever a cover exists. Changing these parameters can separate the intervals. We determine the fewest windows needed for a prescribed number of runs and give two exact ways to compute the counts. The model assumes complete observations and allows coincident arrivals. The examples use synthetic data.

[Article and citation](preprints/acoustic-catalogues/) · [Interrupted computation](lean/IntervalCertificates/AcousticCounts.lean) · [Grid geometry](lean/IntervalCertificates/AcousticGrid.lean) · [Signature checks](computations/signature-cells/)

[**Source counts with missed arrivals and spurious windows**](preprints/imperfect-peaks/paper.pdf)

We separate event loss from spurious detections and derive attainable counts for separated groups. A matching argument determines the fewest sites required to hit a quota of observed windows. A second test can close the search while some branches remain unresolved.

[Article and citation](preprints/imperfect-peaks/) · [Partial coverage](lean/IntervalCertificates/PartialCoverage.lean) · [Stopping rule](lean/IntervalCertificates/FrozenCoverage.lean)

[**Source counts with hidden acoustic peaks**](preprints/hidden-peaks/paper.pdf)

A single missing peak can conceal several arrivals. In a separated catalogue each group still gives either an interval of counts or no counts. One placement of the hidden labels works for the entire interval. Allowing hidden peaks at arbitrary times can change which counts are possible.

[Article and citation](preprints/hidden-peaks/) · [Interval theorem](lean/IntervalCertificates/HiddenMasks.lean) · [Free centres](lean/IntervalCertificates/HiddenContinuous.lean) · [Calculations](computations/hidden-peaks/)

[**Sharp resource bounds for gaps in acoustic source counts**](preprints/isolated-windows/paper.pdf)

With one missed path and one spurious window allowed at each receiver, exactly four or six pulses can fit eight windows per receiver using eight candidate sites. Within the separated model, both resources are minimal for two runs of counts. We determine their joint minima for any prescribed number of runs greater than one.

[Article and citation](preprints/isolated-windows/) · [Resource bounds](lean/IntervalCertificates/IsolatedSharp.lean) · [Prescribed counts](lean/IntervalCertificates/IsolatedInverse.lean) · [Examples](computations/isolated-windows/)

[**How many delay groups realize a prescribed set of source counts?**](preprints/group-counts/paper.pdf)

One additional site can raise the minimum number of delay groups from one to $n$. Take $n$ ordinary windows per receiver, allow $n-2$ missed arrivals and require every window to be hit. To make $n-1$ the only possible count, one group suffices with $n-1$ sites, while $n$ sites need $n$ groups. The design may change at each size.

[Article and citation](preprints/group-counts/) · [One-site jump](lean/IntervalCertificates/GroupJump.lean) · [Exact minimum](lean/IntervalCertificates/GroupComplete.lean) · [Calculations](computations/group-counts/)

[**The sharp increase in delay groups from one extra site**](preprints/group-ratio/paper.pdf)

Hold the target counts and receiver budgets fixed as the site total goes from $M$ to $M+1$. Three ordinary labels, four windows, two allowed drops and no spurious windows give a sharp example. Requiring three as the sole count needs one group at three sites and four groups at four sites. The extension gives the sharp maximum for any positive number of new sites and any initial minimum, and inverts the formula for a fixed group budget.

[Article and citation](preprints/group-ratio/) · [Bound and schedule theorem](lean/IntervalCertificates/GroupRatio.lean) · [Calculations](computations/group-ratio/)

[**Testing a common time shift on binaural room responses**](preprints/binaural-timing/paper.pdf)

A common receiver shift imposes a sharp bound on the range of observed lags. We test it on peak features from Jon Francombe’s IoSR listening room data. We then construct synthetic sets from those features to study errors and ambiguity. A change of one sample in the peak search can halve the required correction in one case.

[Article and citation](preprints/binaural-timing/) · [Data source and calculations](computations/binaural-timing/) · [Spread theorem](lean/IntervalCertificates/TimingSpread.lean)

[**Shared timing shifts under peak selection and rounding**](preprints/robust-shifts/paper.pdf)

A subset of events and a single displacement must work across multiple choices of peaks. A scan of interval endpoints decides whether this is possible while retaining mandatory events and meeting a quota. We bound the effect of rounding lags and test the bound on derived timing features.

[Article and citation](preprints/robust-shifts/) · [Fixed choices](lean/IntervalCertificates/ShiftRobust.lean) · [Timing features and exact calculations](computations/robust-shifts/)

[**Clock rounding and worst-case timing shifts**](preprints/clock-rounding/paper.pdf)

Rounding each timestamp separately at zero clock offsets admits six of the 96 seven-label records at radius two. Just one passes at every pair of offsets. For a fixed set of $n$ events, at most $n^2$ offset pairs suffice to test all real offsets when ties round to even. The displacement can change with the offsets.

[Article and citation](preprints/clock-rounding/) · [Finite criterion](lean/IntervalCertificates/PhaseCriterion.lean) · [Sharp bounds](lean/IntervalCertificates/PhaseBounds.lean) · [Calculations](computations/clock-rounding/)

[**The cost of sharing hidden time windows**](preprints/shared-centers/paper.pdf)

The paper gives a simultaneous optimality test, a bound on the cost of sharing centres and a construction for every intermediate loss under stated radius conditions. It also tests the constraint in a two-receiver example with an unknown emission time.

[Article and citation](preprints/shared-centers/) · [Two receivers](lean/IntervalCertificates/SharedCenterBound.lean) · [Calculations](computations/shared-centers/)

[**Timing shifts and the shortest interval that can erase a contrast**](preprints/timing-blocks/paper.pdf)

In the one new meeting with complete data, 139 seconds is the shortest interval in which a rearrangement of labels can erase the positive contrast. Fifteen other candidate meetings lacked at least one accessible channel, so the planned three-room comparison remains open. A separate analysis of earlier meetings finds sensitivity to subsecond shifts.

[Article and citation](preprints/timing-blocks/) · [Interval test](lean/IntervalCertificates/PairedInterval.lean) · [Data and selection](computations/timing-blocks/)

[**Paired lag tests across three meeting rooms**](preprints/microphone-pairs/paper.pdf)

We compare both pairs in the same 7,108 seconds and give an exact test for how many exchanges of labels change the conclusion. Equal room weights preserve the distinction between meetings and seconds.

[Article and citation](preprints/microphone-pairs/) · [Paired exchange criterion](lean/IntervalCertificates/PairedExchanges.lean) · [Joint frequencies](computations/microphone-pairs/)

[**Shared timing shifts in recorded meetings**](preprints/meeting-overlap/paper.pdf)

Three AMI recordings provide 3,331 complete seconds. Using all ten correlation lags on channels 01 and 05, the two-sample test admits 745 of 1,642 seconds labelled solo and 83 of 391 labelled overlap. On channels 01 and 02 the rates exceed 99% in both groups. This sensitivity limits what the test can tell us about speaker overlap.

[Article and citation](preprints/meeting-overlap/) · [Shift criterion](lean/IntervalCertificates/ShiftConsensus.lean) · [Calculations](computations/meeting-overlap/)

## Linear optimization

[**Joint prescription of all and minimal support counts**](preprints/joint-projections/paper.pdf)

In a chain of pentagons, suppose every inclusion-minimal support uses at most $k$ designated rows. Then every support uses at most $3k$ such rows. Both maxima occur together for every positive $k$. A finite test decides which two sets of counts can occur on the same input, allowing any positive chain length. The [formal proof](lean/IntervalCertificates/JointTriple.lean) establishes the exact threshold, including the exceptional short lengths. The count of distinct pairs at a particular larger cap is a separate computation.

[Article and citation](preprints/joint-projections/) · [Sharp bound](lean/IntervalCertificates/JointSharp.lean) · [Decision procedure](lean/IntervalCertificates/JointDecision.lean) · [Calculations](computations/joint-projections/)

[**Counting optimal supports after clock-path expansion**](preprints/clock-paths/paper.pdf)

Replacing one inequality by two parallel paths preserves the projected feasible set. Counting the new edges separately raises the largest number of optimal supports from 56 to 120. We classify all possible counts for every positive number of parallel paths. In a directed network with positive lengths and the stated endpoint conditions, the number of distinct nonempty unions of shortest paths is odd exactly when a route exists.

[Article and citation](preprints/clock-paths/) · [Edge labels and counts](lean/IntervalCertificates/ClockLabels.lean) · [Parity theorem](lean/IntervalCertificates/ParityTheorem.lean) · [Network examples](computations/clock-paths/)

[**Gaps in seven-block certificate supports**](preprints/seven-block-gaps/paper.pdf)

One example has seven distinct supports, three of them minimal under inclusion. In both cases exactly one or three weights in a designated group can be positive. We characterize a region with this gap and check all seven-block slope words. These weights count rows of a proof. The acoustic model above counts emitting sites and has a separate derivation.

[Article and citation](preprints/seven-block-gaps/) · [Real slopes](lean/IntervalCertificates/GapClassification.lean) · [Finite checks](computations/seven-block-gaps/)

[**Shortest optimality certificates for shifted boxes**](preprints/shortest-box-proofs/paper.pdf)

We characterize every shortest certificate, including ties, for feasible positive displacements of a box. Exactly fourteen different numbers of optimal supports occur. We characterize both largest values, 56 and 48, including the cases with redundant pairs. [Lean classification](lean/IntervalCertificates/BoxCountSpectrum.lean)

[Article and citation](preprints/shortest-box-proofs/) · [All shortest certificates](lean/IntervalCertificates/AllShortest.lean) · [Exact counts](computations/optimal-box-supports/)

[**Counting certificate support families and prescribing gaps in active row counts**](preprints/support-languages/paper.pdf)

Different coefficients can yield the same family of supports. At length four, the 1,715 coordinate cells give 1,014 distinct families. A finite automaton counts one representative per family. Lean connects real certificates to paths, proves selection of a unique representative and determines the exact worst minimum number of active extra rows. The [formal reduction](lean/IntervalCertificates/MachineRefinement.lean) links the real families to the ten-state recurrence. A separate program minimizes both machines.

[Article and citation](preprints/support-languages/) · [Recurrence](lean/IntervalCertificates/LanguageCounts.lean) · [Length bound](lean/IntervalCertificates/RealThreshold.lean) · [Finite verification](computations/support-languages/)

[**Sharp coordinate partitions and delay certificates under box uncertainty**](preprints/support-cells/paper.pdf)

Which changes preserve every certificate support? We find the coarsest partition of each slope that works for all settings of the other slopes. In a second problem, enlarging an interval can raise the shortest proof from three to four model rows even when the optimal radius stays at $41/14$.

[Article and citation](preprints/support-cells/) · [Uniform coordinate theorem](lean/IntervalCertificates/SharpCells.lean) · [Matching primal and dual values](lean/IntervalCertificates/BoxDual.lean) · [Exact calculations](computations/delay-uncertainty/)

[**Shortest dual certificates along a delay axis**](preprints/shortest-certificates/paper.pdf)

One breakpoint has a five-row certificate that disappears on both sides. We classify the minimum radius, shortest support and number of shortest multipliers for every real delay in a fixed interval system.

[Article and citation](preprints/shortest-certificates/) · [Lean proofs](lean/) · [Exact calculations](computations/full-delay-axis/) · [Scope and status](CONTENTS.md)

[**Shortest dual certificates on a chain of pentagons**](preprints/connected-pentagons/paper.pdf)

Can fractional packing predict the number of rows needed for a shortest certificate? In a connected family the gap grows without bound. We compute the gap and count the shortest certificates as a function of chain length. The [Lean theorem](lean/IntervalCertificates/LinearSystem.lean) counts the normalized real vectors. A [second calculation](computations/shortest-vectors/) recovers their coordinates directly. Sections 5 and 6 count every inclusion-minimal certificate by size. For two blocks there are eleven such certificates, only one of which is shortest. [Distribution and exact checks](computations/support-distribution/)

[Article and citation](preprints/connected-pentagons/) · [Lean proofs](lean/) · [Exact calculations](computations/connected-pentagons/) · [Scope and status](CONTENTS.md)

[**Optimal dual certificates under simultaneous measurement shifts**](preprints/optimal-dual-certificates/paper.pdf)

When can a change in a measurement centre reduce the shortest proof of optimality? For one interval system, a single affine expression distinguishes a unique multiplier from a whole segment of multipliers. Both endpoints of the segment use fewer inequalities than any point in its interior.

[Article and citation](preprints/optimal-dual-certificates/) · [Lean proofs](lean/) · [Exact calculations](computations/optimal-dual-certificates/) · [Scope and status](CONTENTS.md)

[**Endpoint supplement**](computations/optimal-dual-certificates/endpoints/ENDPOINTS.md)

For a simultaneous shift of two centres, the minimum support stays at six wherever the optimal radius is $47/17$. At the right endpoint there is a continuum of normalized optimal multipliers, but just one of them uses six rows. At the left endpoint two do. [Exact intervals and Lean proofs](CONTENTS.md#supplement-on-endpoint-certificates)

## Reading the collection

The [catalogue](CONTENTS.md) maps claims to declarations. The [revision history](history.md) records changes in scope. Each paper has its own LaTeX source and citation. The collection includes synthetic examples, measured room responses, labelled arrivals and aggregate statistics from recorded meetings. These studies do not validate human detection in the field.

## Research disclosure

OpenAI ChatGPT and Codex assisted with mathematical arguments, counterexamples, formal proofs, software, tests and writing. The author is responsible for the claims and their presentation. The manuscripts in this collection await peer review. The results do not establish research priority, autonomous discovery or field performance. The private system is outside the scope of the [licenses](LICENSE.md).

## Research and collaboration

For scientific correspondence, independent replication or technology partnerships, contact Melikhan Gürcan at [team@dizzyaudio.com](mailto:team@dizzyaudio.com). You can also reach the author directly at [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com).

Independent checks of the boundary cases and counterexamples are particularly welcome. A useful report identifies the manuscript, statement, revision and a minimal reproducing example.
