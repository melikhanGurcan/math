# Manuscripts and proofs

## Acoustic inverse problems

**Proofs and calculations by question**

| Question | Formal statements | Measurements and scope |
|---|---|---|
| How does a common mean change the minimum piece count? | [Validity](lean/IntervalCertificates/PairedMeanValidity.lean), [two pieces](lean/IntervalCertificates/PairedMeanPositive.lean), [negative targets](lean/IntervalCertificates/PairedMeanSharp.lean) | [Mean condition and exact examples](computations/timing-blocks/mean.md) |
| Which width-eligible pairs fail at length $3k-3$? | [Witnesses](lean/IntervalCertificates/JointEarlyWords.lean), [conditional reduction](lean/IntervalCertificates/JointEarlyReduction.lean) | [Finite comparison](computations/joint-projections/early.py) in Python, [Appendix J](preprints/joint-projections/) |
| Can the clock rule lose without ties? | [Exact counts](lean/IntervalCertificates/ClockUniqueCounts.lean), [lower bounds](lean/IntervalCertificates/ClockUniqueLower.lean), [last pivot](lean/IntervalCertificates/ClockUniqueTerminal.lean) | [Distinct slopes](computations/clock-repair/unique.py) and [seven rows](computations/clock-repair/unique_box.py). The Lean ordering assumes uniqueness wherever a combined move is possible. |
| How does rounding affect a price gap? | [Integer charges](lean/IntervalCertificates/GroupIntUnit.lean), [bound](lean/IntervalCertificates/GroupIntPrice.lean), [rounding](lean/IntervalCertificates/GroupIntRound.lean), [two positions](lean/IntervalCertificates/GroupIntPair.lean) | [Section 32 onwards](preprints/masked-capacity/) and [finite checks](computations/masked-capacity/integer.py) |
| Can the combined clock rule lose to both individual rules? | [Update counts](lean/IntervalCertificates/ClockRouteCounts.lean), [budgets](lean/IntervalCertificates/ClockRouteBudget.lean) | [Three routes](computations/clock-repair/routes.py) under a fixed selection order |
| When does an anchor change the affine minimum? | [Endpoint](lean/IntervalCertificates/PairedEndpointExact.lean), [distinct ratios](lean/IntervalCertificates/PairedEndpointShiftExact.lean) | [Threshold and construction](computations/timing-blocks/anchor.md), [shifted examples](computations/timing-blocks/distinct.py) |
| When is width sufficient within the stable list? | [Both starting modes](lean/IntervalCertificates/JointShortExact.lean) | [Finite words](computations/joint-projections/shortening.py) include the exceptional cap of two for an absent start. |
| How long and how large can floor gaps be? | [Run limits](lean/IntervalCertificates/GroupGapRun.lean), [attainment](lean/IntervalCertificates/GroupGapSharp.lean), [height inequality](lean/IntervalCertificates/GroupGapHeight.lean) | [Exact checks](computations/masked-capacity/runs.py). The even cycle and limiting argument are written proofs in [Sections 30–31](preprints/masked-capacity/). |
| When does a lower bound survive all mixtures? | [Segments](lean/IntervalCertificates/PairedRatio.lean), [finite certificates](lean/IntervalCertificates/PairedRatioComplete.lean), [piece counts](lean/IntervalCertificates/PairedRatioExact.lean) | [Discrete splitting and the limit of a common bound](computations/timing-blocks/ratio.md) |
| Is clearing two clock batches always faster? | [Two rules](lean/IntervalCertificates/ClockSplitCounts.lean), [lost shortcut](lean/IntervalCertificates/ClockSplitSkipCounts.lean), [normalized residuals](lean/IntervalCertificates/ClockCombined.lean) | [Step counts](computations/clock-repair/separation.py) and [90 timed instances](computations/clock-repair/long-study.md) |
| Which two count sets can reach the last two widths? | [Real slopes and both starts](lean/IntervalCertificates/JointTerminalExact.lean) | [Quotient and witnesses](computations/joint-projections/terminal.py) |
| Can a single floor price certify the optimum? | [Counterexample](lean/IntervalCertificates/GroupWeightGap.lean), [branches](lean/IntervalCertificates/GroupWeightBranch.lean), [signed prices](lean/IntervalCertificates/GroupWeightSign.lean) | [Weighted tests](computations/masked-capacity/weighted.py) |
| Can one choice of independent switches work over a range? | [Widths](lean/IntervalCertificates/GroupCountWidth.lean), [simultaneous prices](lean/IntervalCertificates/GroupCountPrice.lean), [mask restriction and ranges](lean/IntervalCertificates/GroupCountUniform.lean), [dual bounds](lean/IntervalCertificates/GroupCountDual.lean) | [Study](preprints/masked-capacity/) · [Optimization checks](computations/masked-capacity/switches-full.json) · [Ranges](computations/masked-capacity/ranges-full.json). The executable search and the weighted extension have separate evidence. |
| How many support pairs occur at cap four? | [Finite transitions](lean/IntervalCertificates/JointLayers.lean), [lengths](lean/IntervalCertificates/JointLayersLength.lean), [105 and 109](lean/IntervalCertificates/JointLayersExact.lean) | [Exact counts, witnesses and negative controls](computations/joint-projections/twelve.json). The totals count distinct pairs of support-count sets. They make no claim about physical source counts. |
| Can a failed middle slope return? | [Families](lean/IntervalCertificates/ClockCentre.lean), [bound](lean/IntervalCertificates/ClockCentreRun.lean), [sharpness](lean/IntervalCertificates/ClockCentreSharp.lean), [endpoint sweep](lean/IntervalCertificates/ClockEdgePrefix.lean) | [Pruning](lean/IntervalCertificates/ClockCentrePrune.lean) · [Tests](computations/clock-repair/centres-full.json) · [Two timing panels](computations/clock-repair/lp-study.md). Timings concern specific implementations. |
| Can interval bounds certify a timing minimum? | [Count and ratio bounds](lean/IntervalCertificates/PairedSlice.lean) and [translation](lean/IntervalCertificates/PairedTilt.lean) | [Initial study](computations/timing-blocks/slice-plan.md) · [Follow-up](computations/timing-blocks/slice-refine.py). The measurements and numerical recovery are separate checks. |
| Does a largest matching have a partition of equal cost? | [Exchange](lean/IntervalCertificates/GroupBergeExchange.lean), [classes](lean/IntervalCertificates/GroupBergeClass.lean), [attainment and unconditional profiles](lean/IntervalCertificates/GroupBergeBarrier.lean) | [Sections 12–15](preprints/masked-capacity/) and [finite checks](computations/masked-capacity/intervals-full.json) |
| Which edges may be changed independently? | [Matching size](lean/IntervalCertificates/GroupBergeInterval.lean), [weighted optimum](lean/IntervalCertificates/GroupBergeWeighted.lean), [count endpoints](lean/IntervalCertificates/GroupBergeCounts.lean) | The [lower endpoint](lean/IntervalCertificates/GroupCountLower.lean) and [all attainable widths](lean/IntervalCertificates/GroupCountWidth.lean) concern preservation of the full count set. |
| Which triples determine the clock radius? | [Pivot](lean/IntervalCertificates/ClockRepairPivot.lean), [jumps](lean/IntervalCertificates/ClockRepairJump.lean), [progress](lean/IntervalCertificates/ClockRepairPass.lean), [decreasing rates](lean/IntervalCertificates/ClockRepairSpeed.lean), [termination](lean/IntervalCertificates/ClockRepairRun.lean) | [Geometric bound and examples](preprints/clock-repair/) are written proofs. [Timing plan](computations/clock-repair/plan.md) and [readings](computations/clock-repair/readings.jsonl). |
| What does cap three allow? | [Lists](lean/IntervalCertificates/JointNine.lean), [soundness](lean/IntervalCertificates/JointNineSound.lean), [coverage](lean/IntervalCertificates/JointNineCover.lean), [short lengths](lean/IntervalCertificates/JointNineShort.lean), [counts](lean/IntervalCertificates/JointNineExact.lean) | [Both starts and 76 witnesses](computations/joint-projections/nine.json). Caps five through nine have separate numerical evidence. |
| Is the contrast positive for every permitted timing schedule? | [Two ratios and recurrences](lean/IntervalCertificates/PairedSign.lean) | [Conditions, counterexamples and seven meetings](computations/timing-blocks/sign.md). The tests give sufficient conditions. |

[How much extra timing tolerance restores agreement?](preprints/clock-repair/paper.pdf) · [LaTeX](preprints/clock-repair/paper.tex) · [Article map](preprints/clock-repair/)

| Claim | Evidence |
|---|---|
| Feasibility from comparisons on at most three observations | [eliminate](lean/IntervalCertificates/ClockRepair.lean) |
| Exact least expansion or permanent obstruction | [weighted and radius](lean/IntervalCertificates/ClockRepairRadius.lean) |
| Deletion decision at a proposed tolerance | [smallLine and branch](lean/IntervalCertificates/ClockRepairDelete.lean) |
| Optimization by deletion and cost bounds | Section 4 written argument and [exact small comparisons](computations/clock-repair/) |

[Two forbidden counts determine local acoustic capacity](preprints/masked-capacity/paper.pdf) · [LaTeX](preprints/masked-capacity/paper.tex) · [Article map](preprints/masked-capacity/)

| Claim | Evidence |
|---|---|
| One forbidden count can explain all larger failures | [single, minimum and uniform](lean/IntervalCertificates/GroupMaskSingle.lean) |
| Two tests suffice simultaneously for every trial size of a slot | [sizeIff, crossing and two](lean/IntervalCertificates/GroupCross.lean) |
| Small conflicts, disjoint deletions and exact search | [compact and packing](lean/IntervalCertificates/GroupMask.lean), [solveExact and enclose](lean/IntervalCertificates/GroupMaskSearch.lean), [exactCertificate](lean/IntervalCertificates/GroupMaskBound.lean) |
| Two profile algorithms and complexity bounds | Written proofs in Sections 4 and 5. [Calculation and certificate checker](computations/masked-capacity/) and [extended comparison](computations/masked-capacity/full.json) |
| Partition tables and the matching condition | [Decomposition](lean/IntervalCertificates/GroupCut.lean), [entries](lean/IntervalCertificates/GroupCutTable.lean), [profiles](lean/IntervalCertificates/GroupCutProfile.lean) and [matching](lean/IntervalCertificates/GroupCutMatching.lean). The original conditional form is retained. Section 12 discharges its hypothesis for finite simple graphs. |
| Trial count and certificates | [Bound](lean/IntervalCertificates/GroupCutSparse.lean), [reachability](lean/IntervalCertificates/GroupCutReach.lean), [least prefix table](lean/IntervalCertificates/GroupCutFrontier.lean) and [reader](computations/masked-capacity/reader.py). Exact worst-case sum and asymptotics are written proofs. |

[Adding pulse sites without moving the original layout](preprints/anchored-sites/paper.pdf) · [LaTeX](preprints/anchored-sites/paper.tex) · [Article map](preprints/anchored-sites/)

| Claim | Evidence |
|---|---|
| Sections 1–3, extensions preserving sites and timing | [exact](lean/IntervalCertificates/GroupAnchoredSchedule.lean), [installed](lean/IntervalCertificates/GroupAnchoredLayout.lean), [leastObstruction and delayed](lean/IntervalCertificates/GroupAnchoredExamples.lean) |
| Section 4, price of planning ahead | [stages](lean/IntervalCertificates/GroupAnchoredStages.lean) and [costIdentity](lean/IntervalCertificates/GroupAnchoredCost.lean) |
| Section 5, arbitrary allowed pairs and prefix closure | [criterion and between](lean/IntervalCertificates/GroupFill.lean) at the graph level |
| Section 6, unbounded gap for maximal choices | [minimumCover and unbounded](lean/IntervalCertificates/GroupGreedy.lean) · [Independent small graphs](computations/anchored-sites/) |

**Extensions to related studies**

* [All positive lengths](preprints/joint-projections/) at caps 0, 1 and 2. [Calculation](lean/IntervalCertificates/JointSmall.lean) and [totals](lean/IntervalCertificates/JointSmallLengths.lean).
* [Shared clock tests](preprints/shared-centers/). [Triples](lean/IntervalCertificates/SharedTriple.lean), [one tight pair](lean/IntervalCertificates/SharedTriplePivot.lean) and [scan](lean/IntervalCertificates/SharedTripleScan.lean).
* [Two timing changes](preprints/timing-blocks/). [Thresholds and attainment](lean/IntervalCertificates/PairedDouble.lean) and [numerical study](computations/timing-blocks/double.md).

* [Shared centres, Section 5](preprints/shared-centers/). [All scores](lean/IntervalCertificates/SharedCenterSharp.lean) holds for at least two centres and arbitrary nonnegative radii. [Point histograms](lean/IntervalCertificates/SharedCenterPoint.lean) give the two-receiver classification at one centre. The [mixed one-centre theorem](lean/IntervalCertificates/SharedMixSpectrum.lean) treats arbitrary nonnegative radii. For a shared shift see the [two-coefficient test](lean/IntervalCertificates/SharedMixClock.lean) and [three-coefficient obstruction](lean/IntervalCertificates/SharedMixBoundary.lean). [Enumeration](computations/shared-centers/point.py).
* [Timing changes, Sections 5–7](preprints/timing-blocks/). [Budget threshold](lean/IntervalCertificates/PairedBudget.lean), [tradeoff](lean/IntervalCertificates/PairedTradeoff.lean), [single change](lean/IntervalCertificates/PairedJump.lean). The [measurements](computations/timing-blocks/robustness.md) use previously available recordings. Sections 8–9 add [bounded changes](computations/timing-blocks/bounded.md) and [proofs about thresholds and selecting cuts](lean/IntervalCertificates/PairedLimit.lean).

[Gaps in source counts from direct and reflected arrivals](preprints/acoustic-catalogues/paper.pdf) · [LaTeX](preprints/acoustic-catalogues/paper.tex) · [Article map](preprints/acoustic-catalogues/)

| Claim | Evidence |
|---|---|
| Interpolation at fixed parameters | [extendCover, interpolate, interval](lean/IntervalCertificates/AcousticCover.lean) |
| One union over common settings and a stopping rule | [unionIntervals, interrupted, earlyClosure](lean/IntervalCertificates/AcousticCounts.lean) |
| At least 4r−2 labels for r runs | [separation](lean/IntervalCertificates/AcousticCounts.lean) assumes two-label masks. The physical reduction and converse construction are written. |
| Realizations and boundary perturbations | [Exact synthetic examples and continuous elimination](computations/acoustic-catalogues/) |
| Half and quarter grids | [halfGrid, quarterGrid](lean/IntervalCertificates/AcousticGrid.lean) for integral strips. [Elimination](lean/IntervalCertificates/ArrivalBands.lean) and [the physical denominator criterion](lean/IntervalCertificates/ArrivalCatalogues.lean) have Lean proofs, with [finite checks](computations/signature-cells/). |

The [real perturbation theorem](lean/IntervalCertificates/PeakCounts.lean) classifies all twelve independent shifts in the closed unit cube. [Witnesses](lean/IntervalCertificates/PeakWitness.lean) give the exact four-site sets and their emission times at the exceptional boundary.

[Source counts with missed arrivals and spurious windows](preprints/imperfect-peaks/paper.pdf) · [LaTeX](preprints/imperfect-peaks/paper.tex) · [Article map](preprints/imperfect-peaks/)

| Claim | Evidence |
|---|---|
| Partial coverage for masks of size at most two | [exactPartial](lean/IntervalCertificates/PartialCoverage.lean) |
| Early closure under fixed choices and per-receiver quotas | [Branch.stop](lean/IntervalCertificates/FrozenCoverage.lean) |
| Separated groups and independent receiver budgets | [formula, shiftStable](lean/IntervalCertificates/BudgetFormula.lean), [Schedule.exactCounts](lean/IntervalCertificates/BudgetPhysical.lean) and [graph realizations](lean/IntervalCertificates/BudgetResources.lean) |
| Star forests, timing changes and relaxations | Written derivations and [exact cases](computations/imperfect-peaks/) |

[Source counts with hidden acoustic peaks](preprints/hidden-peaks/paper.pdf) · [LaTeX](preprints/hidden-peaks/paper.tex) · [Article map](preprints/hidden-peaks/)

| Claim | Evidence |
|---|---|
| Coverage and one placement for a complete interval | [covering](lean/IntervalCertificates/HiddenCoverage.lean), [disjunction, interval, best](lean/IntervalCertificates/HiddenMasks.lean) |
| Separated arrival equations and a strict difference between models | [exactCounts](lean/IntervalCertificates/HiddenArrivals.lean), [relax, strict](lean/IntervalCertificates/HiddenComparison.lean) |
| Dropping paths or covering them with hidden windows | [step, dual](lean/IntervalCertificates/HiddenResidual.lean) and [deleteIff, continuousIff](lean/IntervalCertificates/HiddenContinuous.lean) |
| Mixed min-max formula and price search | [minmax](lean/IntervalCertificates/HiddenMinmax.lean), [binary search](lean/IntervalCertificates/HiddenThreshold.lean) and [finite checks](computations/hidden-peaks/) |
| Possible sizes of tight certificates and shortest strict rejection | [sizeSpectrum](lean/IntervalCertificates/HiddenSpectrum.lean) and [shortestRefutation](lean/IntervalCertificates/HiddenRefutation.lean) |

[Sharp resource bounds for gaps in acoustic source counts](preprints/isolated-windows/paper.pdf) · [LaTeX](preprints/isolated-windows/paper.tex) · [Article map](preprints/isolated-windows/)

| Claim | Evidence |
|---|---|
| Window and site minima in the separated model | [Schedule bounds](lean/IntervalCertificates/BudgetRuns.lean), [resourceIff, jointLower, jointAttained](lean/IntervalCertificates/IsolatedSharp.lean) |
| Prescribed sets in the central interval | [inverseIff](lean/IntervalCertificates/IsolatedInverse.lean) and [installation of groups](lean/IntervalCertificates/BudgetInstall.lean) |
| Least number of groups under a site allowance | Written argument and [finite checks](computations/isolated-windows/) |

[How many delay groups realize a prescribed set of source counts?](preprints/group-counts/paper.pdf) · [LaTeX](preprints/group-counts/paper.tex) · [Article map](preprints/group-counts/)

| Claim | Evidence |
|---|---|
| A one-site increase takes the minimum from one to $n$ groups | [jump](lean/IntervalCertificates/GroupJump.lean) for every allowed perturbation, independent of the two graph inputs |
| Lower bound for a prescribed target at an exact site total | [Group capacities](lean/IntervalCertificates/GroupBarrier.lean) and [right endpoints](lean/IntervalCertificates/GroupLower.lean) |
| Constructive allocation and sharp criterion | [GroupUpper](lean/IntervalCertificates/GroupUpper.lean), [criterion](lean/IntervalCertificates/GroupOptimum.lean) and [scheduleCriterion](lean/IntervalCertificates/GroupSchedule.lean) and [exactMinimum](lean/IntervalCertificates/GroupComplete.lean) |
| Extremal graph bound and realizations used by that criterion | [Matching upper bound](lean/IntervalCertificates/GroupBound.lean), [construction](lean/IntervalCertificates/GroupSupply.lean) and [switches](computations/group-counts/direct.py) |

[The sharp increase in delay groups from one extra site](preprints/group-ratio/paper.pdf) · [LaTeX](preprints/group-ratio/paper.tex) · [Article map](preprints/group-ratio/)

| Claim | Evidence |
|---|---|
| Largest factor from one additional candidate site | [scheduleRatio](lean/IntervalCertificates/GroupRatio.lean), [ratioAttained](lean/IntervalCertificates/GroupRatioSharp.lean) and [cases](computations/group-ratio/) |
| Exact equality conditions and sharp growth for all positive increments | [scheduleEquality](lean/IntervalCertificates/GroupEquality.lean), [allHorizons and scheduleHorizons](lean/IntervalCertificates/GroupHorizonSharp.lean) |
| Sharp factor with a fixed threshold and uniform factor for thresholds at least three | [fixedSchedule and fixedAttained](lean/IntervalCertificates/GroupRestricted.lean), [manyExact](lean/IntervalCertificates/GroupRestrictedLimit.lean) |
| Sharp estimate at fixed threshold and initial minimum | [stepSchedule and stepAttained](lean/IntervalCertificates/GroupFixedEnvelopeSharp.lean), [stepFormula](lean/IntervalCertificates/GroupRestrictedSearch.lean) |
| Number of extra sites guaranteed at a fixed budget | [coversIff](lean/IntervalCertificates/GroupAllowance.lean), [boundary checks](computations/group-ratio/allowance.py) |

[The cost of sharing hidden time windows](preprints/shared-centers/paper.pdf) · [LaTeX](preprints/shared-centers/paper.tex) · [Article map](preprints/shared-centers/)

| Claim | Evidence |
|---|---|
| Simultaneous optimality and two-receiver cost | [criterion](lean/IntervalCertificates/SharedCenter.lean) and [gapBound](lean/IntervalCertificates/SharedCenterBound.lean) |
| Several receivers | [balancedUpper](lean/IntervalCertificates/SharedCenterRows.lean) and [quota calculation](lean/IntervalCertificates/SharedCenterQuota.lean) with [geometric interpolation for two or more centres](lean/IntervalCertificates/SharedCenterSharp.lean) and [tests](computations/shared-centers/) |
| One source with a shared wall | [separateWall and wall](lean/IntervalCertificates/SharedCenterWall.lean) |

[Timing shifts and the shortest interval that can erase a contrast](preprints/timing-blocks/paper.pdf) · [LaTeX](preprints/timing-blocks/paper.tex) · [Article map](preprints/timing-blocks/)

| Claim | Evidence |
|---|---|
| Reassigning labels within an interval at fixed class totals | [capacityMono, capacitySharp and blockIff](lean/IntervalCertificates/PairedInterval.lean) |
| Shortest intervals and timing sensitivity | [Protocol](computations/timing-blocks/plan.md), [supplement](computations/timing-blocks/supplement.md) and [calculation](computations/timing-blocks/). Signal processing and scans are outside Lean. |

[Testing a common time shift on binaural room responses](preprints/binaural-timing/paper.pdf) · [LaTeX](preprints/binaural-timing/paper.tex) · [Research note](preprints/binaural-timing/)

| Claim | Evidence |
|---|---|
| Common displacement and bounded endpoint errors | [commonShiftIff](lean/IntervalCertificates/TimingSpread.lean) |
| Single-channel feature measurements and synthetic unions | [Timing data, source and calculations](computations/binaural-timing/) |
| Sensitivity to a one-sample change in the search window | [Optional recalculation](computations/binaural-timing/sensitivity.py) using original responses |

[Shared timing shifts under peak selection and rounding](preprints/robust-shifts/paper.pdf) · [LaTeX](preprints/robust-shifts/paper.tex) · [Article map](preprints/robust-shifts/)

| Claim | Evidence |
|---|---|
| Mandatory events and a positive quota | [requiredScan, spanIff, optimalPair](lean/IntervalCertificates/ShiftConsensus.lean) |
| Same retained indices and displacement across tests | [fixedChoice, adaptationGap](lean/IntervalCertificates/ShiftRobust.lean) |
| Rounding conditions and sharp quarter-sample bound | [quantized, quarterBound, tightPair](lean/IntervalCertificates/ShiftRounding.lean) |
| Empirical comparisons on derived features | [Peak selection](computations/robust-shifts/check.py) and [exact decimal lag comparison](computations/robust-shifts/quantization.py) |

[Clock rounding and worst-case timing shifts](preprints/clock-rounding/paper.pdf) · [LaTeX](preprints/clock-rounding/paper.tex) · [Article map](preprints/clock-rounding/)

| Claim | Evidence |
|---|---|
| Largest change in a rounded increment under the nearest-even rule | [Nearest, increment, extremum](lean/IntervalCertificates/PhaseExtremum.lean) |
| One retained set for all pairs of clock offsets, with displacement fitted afterwards | [robust, sampled, quota](lean/IntervalCertificates/PhaseCriterion.lean) |
| Sharp half-sample radius bounds for separate timestamp rounding | [original, forward, recover, tight](lean/IntervalCertificates/PhaseBounds.lean) |
| Choosing labels before observing the offsets | [minimax](lean/IntervalCertificates/PhaseMinimax.lean) and [nearby phases](lean/IntervalCertificates/PhaseSelection.lean) |
| Smallest sharp example with a required origin and quota two | [fiveSharp](lean/IntervalCertificates/PhaseQuota.lean) and [fiveNecessary](lean/IntervalCertificates/PhaseLeast.lean) |
| Comparison with rounding a lag directly on 96 dEchorate records | [Finite calculation over clock phases](computations/clock-rounding/check.py) |

[Paired lag tests across three meeting rooms](preprints/microphone-pairs/paper.pdf) · [LaTeX](preprints/microphone-pairs/paper.tex) · [Article map](preprints/microphone-pairs/)

| Claim | Evidence |
|---|---|
| Minimal label exchanges within one meeting | [exchangeIff](lean/IntervalCertificates/PairedExchanges.lean), [aggregate check](computations/microphone-pairs/check.py) |
| Six additional meetings, two pairs and two quotas | [Plan](computations/microphone-pairs/plan.md), [sources](computations/microphone-pairs/) and [extraction](computations/microphone-pairs/extract.py) |

[Shared timing shifts in recorded meetings](preprints/meeting-overlap/paper.pdf) · [LaTeX](preprints/meeting-overlap/paper.tex) · [Article map](preprints/meeting-overlap/)

| Claim | Evidence |
|---|---|
| Minimum radius from the narrowest span meeting a quota | [spanIff](lean/IntervalCertificates/ShiftConsensus.lean) applied to each set of ten lags |
| Peak and correlation results for two microphone pairs on the same 3,331 seconds | [AMI sources and processing](computations/meeting-overlap/), [optional extraction](computations/meeting-overlap/extract.py) and [aggregate check](computations/meeting-overlap/check.py) |

The meeting groups use automatically aligned word times. Lean verifies the mathematical span test. Signal extraction and grouping are separate computations.

## Linear optimization · Sensitivity of interval systems

### [Optimal dual certificates under simultaneous measurement shifts](preprints/optimal-dual-certificates/paper.pdf)

[LaTeX](preprints/optimal-dual-certificates/paper.tex) · [Model and citation](preprints/optimal-dual-certificates/README.md) · [Formal verification](lean/README.md) · [Rational check](computations/optimal-dual-certificates/README.md)

| Result in the paper | Lean declaration in `IntervalCertificates.Room` |
|---|---|
| Three critical radii | [threeRadii](lean/IntervalCertificates/Sharp.lean) |
| Inclusion of the closed boxes | [boxes](lean/IntervalCertificates/Face.lean), [fromBand](lean/IntervalCertificates/Geometry.lean) |
| Optimal value and sign of the slack | [regionValue](lean/IntervalCertificates/Geometry.lean) |
| All normalized multipliers and uniqueness | [allMultipliers, uniqueIff](lean/IntervalCertificates/Geometry.lean) |
| Unique segment parameter on the boundary | [boundaryIff](lean/IntervalCertificates/Geometry.lean) |
| Support sizes and minimum | [massFive, massSix, massSeven](lean/IntervalCertificates/Sizes.lean), [fullMinimum, interiorMass](lean/IntervalCertificates/Complete.lean) |
| Exact open slice for the strict witness condition | [exactSlice, sliceUnique](lean/IntervalCertificates/Slice.lean) |

**Status.** Local Lean checks and separate finite calculations are available. Independent comparison, human review and assessment of prior work remain open. The claims concern one explicit synthetic matrix. No general speed claim is made.

### [Supplement on endpoint certificates](computations/optimal-dual-certificates/endpoints/ENDPOINTS.md)

In this supplement only, centres 2 and 5 move together by $t$ and all other centres remain fixed. Write $a=-168/17$ and $c=540/17$. Each statement in the table concerns the level $R(t)=47/17$. The original manuscript has not been revised to include the supplement.

| Condition | Exact set of shifts | Lean result in `IntervalCertificates.Room` |
|---|---|---|
| Optimal value $47/17$ | $[a,c]$ | [optimalClosedSlice](lean/IntervalCertificates/Closed.lean) |
| Optimal value $47/17$ and a unique normalized optimal multiplier | $(a,c)$ | [optimalAndUnique](lean/IntervalCertificates/Closed.lean) |
| Optimal value $47/17$ and minimum support six | $[a,c]$ | [closedMinimum](lean/IntervalCertificates/Shortest.lean) |
| Optimal value $47/17$ and exactly one shortest normalized optimal multiplier | $(a,c]$ | [uniqueShortest](lean/IntervalCertificates/Shortest.lean) |

The [endpoint proof](lean/IntervalCertificates/Support.lean) gives the full parametrization, possible support sizes and shortest multipliers at each end. Its declarations are under `Endpoints.Left` and `Endpoints.Right`. The [enumeration](computations/optimal-dual-certificates/endpoints/verify_supports.py) tests each nonempty proper subset of both active sets. Neither result asserts uniqueness of the primal solution.

## [Shortest dual certificates along a delay axis](preprints/shortest-certificates/paper.pdf)

[LaTeX](preprints/shortest-certificates/paper.tex) · [Source and citation](preprints/shortest-certificates/) · [Exact profile](computations/full-delay-axis/) · [The exceptional face](computations/full-delay-axis/EXCEPTIONAL.md)

Only one measurement centre varies here. This axis is distinct from the simultaneous shift in the first paper. The declarations below are in the namespace `IntervalCertificates`.

| Question | Result in Lean |
|---|---|
| What is the optimal radius and minimum signed support for every real delay? | [Axis.wholeLine and Axis.classification](lean/IntervalCertificates/AxisDiagram.lean) |
| Which delays attain either minimum? | [Axis.ranges and Axis.jointMinimum](lean/IntervalCertificates/GlobalMinima.lean) |
| Where are there two shortest multipliers? | [Axis.allCounts](lean/IntervalCertificates/Multiplicity.lean) |
| Which multipliers attain at 64/3? | [Exceptional.parametrization and Exceptional.coordinates](lean/IntervalCertificates/Exceptional.lean) |
| Can the shortest multiplier there attain anywhere else? | [Exceptional.shortestPointOnly](lean/IntervalCertificates/Exceptional.lean) |

The affine rank argument for the full table is supplied in writing and in rational calculations. Lean proves the displayed profile and shortest counts through direct statements about the model.

## [Shortest dual certificates on a chain of pentagons](preprints/connected-pentagons/paper.pdf)

[LaTeX](preprints/connected-pentagons/paper.tex) · [Source and citation](preprints/connected-pentagons/) · [Model, written proofs and checks](computations/connected-pentagons/)

| Object | Result in the Lean namespace `IntervalCertificates.Pentagons` |
|---|---|
| Normalized chain weights and the explicit packing hypergraph | [exactMinimum, exactFractional, everySix](lean/IntervalCertificates/Pentagons.lean) |
| Counting recurrence | [wordCounts](lean/IntervalCertificates/Counting.lean) |
| Expanded lists of word costs | [exactEnumeration and shortestCounts](lean/IntervalCertificates/Enumeration.lean) |

### From the linear program to the count

[Revised manuscript](preprints/connected-pentagons/paper.pdf) · [Exact comparison of vectors](computations/shortest-vectors/)

The main statement [fullSystem](lean/IntervalCertificates/LinearSystem.lean) quantifies over the real row weights that annihilate every primal point. The support minimum is taken over the whole normalized dual set. For a chain of 60 blocks the result is 101 rows and exactly 42 shortest vectors. The proofs below use the namespace `IntervalCertificates.Pentagons`.

| Step | Lean result |
|---|---|
| Row weights, support and legal words | [Definitions](lean/IntervalCertificates/Words.lean) |
| Minimum and uniqueness on a minimum support | [normalLower, prune, normalUnique](lean/IntervalCertificates/Reduction.lean) |
| Every certificate meets the cuts | [pairPositive, normalCovers](lean/IntervalCertificates/Supports.lean) |
| Every cover contains a legal footprint | [coverWord, footprintCovers](lean/IntervalCertificates/Cover.lean) |
| Every legal word yields a normalized certificate | [liftWord](lean/IntervalCertificates/Lift.lean) |
| Enumeration without duplicate words | [wordEnumeration, wordCard](lean/IntervalCertificates/WordCounts.lean) |
| The bijection and multiplicity | [supportBijection, certificateCount](lean/IntervalCertificates/Multipliers.lean) |
| Matrix entries, cancellation and improving directions | [balancedValue, remainingBound, cutZero](lean/IntervalCertificates/Deletions.lean) |
| Improving sets, packing and dual normalization | [minimalImprovement, exactImprovingPacking, normalIff](lean/IntervalCertificates/Improvement.lean) |
| Distinct pair and triple counts | [cutPartition, cutCounts](lean/IntervalCertificates/CutCounts.lean) |
| The perimeter as a Hamiltonian cycle | [boundaryHamiltonian, boundaryConnected](lean/IntervalCertificates/Perimeter.lean) |

The manuscript assumes at least one block. Some counting results also cover the formal two-row, zero-block case. Proofs and exact tests do not establish priority, external review or performance on acoustic observations.

### All inclusion-minimal certificates

[Theorem 2 and its proof](preprints/connected-pentagons/paper.pdf) · [Full distribution and exact checks](computations/support-distribution/)

An inclusion-minimal support admits no certificate on a proper subset. It may be larger than the smallest support in the system. The following results count normalized real certificates with this property. The deficit is defined by the equation $s+k=2m+1$, where $s$ is the support size. The word length is $n=m+1$.

| Step | Lean result |
|---|---|
| Definitions and the local criterion | [Essential](lean/IntervalCertificates/Essential.lean), [minimalIffEssential](lean/IntervalCertificates/Critical.lean) |
| The number of ACB occurrences determines the size | [sizeByTriples, realizeSize, essentialSizes](lean/IntervalCertificates/Spectrum.lean) |
| Real certificates correspond bijectively to essential words | [uniqueIrreducible, irreducibleBijection, irreducibleSizes, fibreBijection](lean/IntervalCertificates/Irreducible.lean) |
| Total recurrence | [essentialCount, wordTotalRecurrence](lean/IntervalCertificates/Total.lean) |
| Marked states and exact multiplicities | [States](lean/IntervalCertificates/Marks.lean), [essentialFibreCount](lean/IntervalCertificates/Fibres.lean) |
| Initial conditions and coefficient recurrence | [initialFrequencies, bivariateRecurrence](lean/IntervalCertificates/Series.lean) |
| The finite binomial sum | [belowDegree, coefficientFormula](lean/IntervalCertificates/Coefficients.lean) |
| Cardinalities of the real solution sets | [allIrreducibles, exactFibre, distributionFormula, emptyFibre](lean/IntervalCertificates/Distribution.lean) |

The formal proof establishes the coefficient recurrence and the explicit sum using natural numbers. The manuscript's generating series derivation is a separate written argument. The specialization ignoring size is OEIS A106805 indexed by word length. No priority claim is made.

## Changing every extra row

In block $i$ replace the fifth row by $(1,-\tau_i)$ in its own pair of columns. All coefficients are real and may vary independently.

| Result | Proof |
|---|---|
| Cancellation for the displayed matrix | [normalIffAt](lean/IntervalCertificates/MatrixAt.lean) |
| Positive rescaling and surjective test maps | [rescalingIff](lean/IntervalCertificates/Rescaling.lean) |
| Lifting and the necessary cuts | [liftAt](lean/IntervalCertificates/LiftAt.lean), [normalCoversAt](lean/IntervalCertificates/SupportsAt.lean) |
| Minimal certificates and their size distribution | [stableBijection, stableFrequency](lean/IntervalCertificates/Stability.lean) |
| Decomposition for arbitrary real coefficients | [supportDecompositionAt](lean/IntervalCertificates/DecompositionAt.lean) |
| Sharp threshold for every support | [exactStability](lean/IntervalCertificates/AllSupports.lean) |
| Finer partition outside the stable range | [Lean theorem](lean/IntervalCertificates/SharpCells.lean) and [exact checks](computations/coefficient-stability/) |

The sharp threshold concerns preservation of the indexed support family. It does not assert preservation of the multiplier values. The all-real partition into seven cells per internal block and five for the last is now [formalized](lean/IntervalCertificates/SharpCells.lean).

## Conditioning the delay model

[Certificate supports under perturbation and conditioning](preprints/certificate-stability/paper.pdf) · [LaTeX](preprints/certificate-stability/paper.tex) · [Article map](preprints/certificate-stability/)

The paper connects two previously separate examples. The sharp stability result above is Theorem 1. Theorem 2 is the written partition argument. For Theorem 3 see [Conditioning](lean/IntervalCertificates/Conditioning.lean).

| Claim | Evidence |
|---|---|
| Feasible point, optimal radius and exactly five active rows on the open interval | `conditioningWitness`, `conditioningRange` |
| Reflected one-block cancellation and weighted mass | `conditioningNormals`, `conditioningWeight` |
| A normalized triple fails when the original columns are restored | `conditioningObstruction` |
| Full list of triples, endpoints and direct row obstruction | [Written argument and enumeration](computations/conditioned-delay/) |

## Coefficient cells and uncertain delay measurements

[Sharp coordinate partitions and delay certificates under box uncertainty](preprints/support-cells/paper.pdf) · [LaTeX](preprints/support-cells/paper.tex) · [Provenance and scope](preprints/support-cells/) · [Overview of the three families](overview.pdf)

| Statement | Verification |
|---|---|
| Transport along a finite chain with real slopes | [cellSuffices](lean/IntervalCertificates/LocalCells.lean) |
| Tests at one position separate the cells | [cellNecessary](lean/IntervalCertificates/SeparateCells.lean) |
| Coarsest uniform coordinate partition | [sharpCoordinate and allEnvironments](lean/IntervalCertificates/SharpCells.lean) |
| Strict interior rigidity of normalized certificates | [strictRigidity](lean/IntervalCertificates/UncertainDelay.lean) |
| Feasibility and minimum radius under coupled displacement | [shiftedEpigraph and shiftedLaw](lean/IntervalCertificates/ShiftedDelay.lean) |
| Attainment of the dual maximum | [shiftedDualMaximum](lean/IntervalCertificates/BoxDual.lean) |
| Minimum support counts for contact patterns and shifts | [Written reduction and rational enumeration](computations/delay-uncertainty/) |

The uniform theorem quantifies over the other slopes. Different product cells need not have different support families in a particular environment. The box calculations report model rows and total rows separately. The Lean dual attainment result alone does not establish minimality.

## Minimum size and multiplicity under box uncertainty

[Shortest optimality certificates for shifted boxes](preprints/shortest-box-proofs/paper.pdf) · [LaTeX](preprints/shortest-box-proofs/paper.tex) · [Article map](preprints/shortest-box-proofs/)

| Claim | Evidence |
|---|---|
| Only six original rows can be active in a matching certificate | [shiftedFace](lean/IntervalCertificates/ShiftFace.lean) |
| Seven nonnegative losses and the three affine regimes | [coneOptimalIff, coneDecomposition](lean/IntervalCertificates/ShiftCone.lean) |
| Both sharp size bounds, the full plateau and the jump at 41/14 | [minimumThree, minimumFour, plateau, sizeJump](lean/IntervalCertificates/ShiftMinimum.lean) |
| All optimal points at that radius | [optimalSegment](lean/IntervalCertificates/OptimalSegment.lean) |
| Every shortest vector and the exact condition for ties | [shortestIff, simultaneousMinimum, multipleShortestIff](lean/IntervalCertificates/AllShortest.lean) |
| Support formula and upper bound | [supportCount, supportBound](lean/IntervalCertificates/BoxCount.lean) and [80 exact checks](computations/optimal-box-supports/) |
| Values 56 and 48, necessary and sufficient conditions | [maximumIff, secondIff](lean/IntervalCertificates/BoxCountExtrema.lean) |
| Complete spectrum over real parameters | [spectrum](lean/IntervalCertificates/BoxCountSpectrum.lean) |

## Expansion of a clock constraint

[Counting optimal supports after clock-path expansion](preprints/clock-paths/paper.pdf) · [LaTeX](preprints/clock-paths/paper.tex) · [Article map](preprints/clock-paths/)

| Claim | Evidence |
|---|---|
| Projection onto the original variables and compression of path flows | [ClockSystem](lean/IntervalCertificates/ClockSystem.lean) |
| Parallel paths with separate labels for each edge | [physicalCount, physicalSpectrum, diamondSpectrum](lean/IntervalCertificates/ClockLabels.lean) |
| Number of possible counts and two largest values | [spectrumSizes, extremes](lean/IntervalCertificates/ClockExtrema.lean) |
| Signed cancellation and distinct unions in an increasing network | [routeLive](lean/IntervalCertificates/ParityLive.lean), [signedZero](lean/IntervalCertificates/ParitySigned.lean), [signedNonempty](lean/IntervalCertificates/ParityCount.lean) and [unionsEq](lean/IntervalCertificates/ParityPaths.lean) |
| Signed count and parity of distinct nonempty shortest-path unions | [familiesEq](lean/IntervalCertificates/ParityShortest.lean), [minimumExists, minimumPotential](lean/IntervalCertificates/ParityTrails.lean), [networkSum, networkSplit, oddIff](lean/IntervalCertificates/ParityTheorem.lean) |
| Equal rank parities in each nontrivial interval of unions | [interval sum](lean/IntervalCertificates/ParityGrading.lean), [rank-two intervals and inversion](lean/IntervalCertificates/ParityConsequences.lean), [examples](computations/clock-paths/) |

## Families of supports and possible row counts

[Counting certificate support families and prescribing gaps in active row counts](preprints/support-languages/paper.pdf) · [LaTeX](preprints/support-languages/paper.tex) · [Article map](preprints/support-languages/)

| Claim | Evidence |
|---|---|
| Equivalence on minimal supports and two-block collision | [minimalSupportsIff, twoBlockUnique](lean/IntervalCertificates/Collision.lean) |
| Vanishing prefixes and indistinguishable coefficients | [prefixBarrier, prefixCollision, terminalBarrier](lean/IntervalCertificates/PrefixBarrier.lean) |
| Comparison of real supports by a finite alphabet and choice of least representatives | [supportPathIff](lean/IntervalCertificates/AutomatonPaths.lean), [canonicalReal](lean/IntervalCertificates/AutomatonLex.lean) and [familyCount](lean/IntervalCertificates/AutomatonCount.lean) |
| Recurrence for the given ten-state accepting table | [initial, recurrence](lean/IntervalCertificates/LanguageCounts.lean) |
| Simultaneous prescription on all and minimal supports | [prescribe, singletonLower, universalIff](lean/IntervalCertificates/PrescribedProjection.lean) and [rational regression cases](computations/support-languages/check.py) |
| All possible projections across positive lengths, including zero | [classifyRange, allShapes](lean/IntervalCertificates/PrescribedRange.lean) |
| Shortest input with different projections | [contrast, shorterEqual](lean/IntervalCertificates/PrescribedContrast.lean) |
| Four-step pattern and inverse threshold for that sixteen-state table | [cycle, worst, threshold](lean/IntervalCertificates/ProjectionBound.lean) |
| Counting with ten states | [countOfRefinement](lean/IntervalCertificates/AutomatonReduction.lean) uses [refines](lean/IntervalCertificates/MachineRefinement.lean), now proved for the real support families. [Minimal state counts](lean/IntervalCertificates/MachineMinimal.lean) and separate checks in [Python](computations/support-languages/). |
| Sharp bound on the minimum over real certificates | [Relative costs](lean/IntervalCertificates/ReverseCosts.lean), [sharpPathBound](lean/IntervalCertificates/ReverseSweep.lean) and [realWorst, realThreshold](lean/IntervalCertificates/RealThreshold.lean) |

[Joint prescription of all and minimal support counts](preprints/joint-projections/paper.pdf) · [LaTeX](preprints/joint-projections/paper.tex) · [Article map](preprints/joint-projections/)

| Claim | Evidence |
|---|---|
| All and inclusion-minimal support counts on the same input | [ordinary, minimal, finiteAt](lean/IntervalCertificates/JointPaths.lean) |
| Removing initial steps without changing either projection | [strip](lean/IntervalCertificates/JointStrip.lean), [forceSilent](lean/IntervalCertificates/JointHorizon.lean) |
| Active positions and the sharp factor of three | [finalSegment, realWidth](lean/IntervalCertificates/JointWidth.lean), [thinBlock](lean/IntervalCertificates/JointBlocks.lean) and [sharpWidth](lean/IntervalCertificates/JointSharp.lean) |
| Finite search across all positive lengths and stability for lengths at least $3k+3$ when minimal counts are at most $k$ | [jointIff, stableTest](lean/IntervalCertificates/JointBound.lean), [testIff](lean/IntervalCertificates/JointDecision.lean) |
| Full intervals attained together and 40 possible pairs when minimal counts are at most three | Written construction and [finite classification](computations/joint-projections/) |
| Counts through a minimal-support limit of eight and persistence | [State computation](computations/joint-projections/growth.py) with [witness checks](computations/joint-projections/growth.json) |
| Exact onset at $3\max(1,k)$ | [Proof for all positive lengths](lean/IntervalCertificates/JointTriple.lean), [trajectory correspondence](lean/IntervalCertificates/JointBridge.lean), [short layers](lean/IntervalCertificates/JointFiniteShort.lean), [replacement](lean/IntervalCertificates/JointFiniteReplace.lean), [computational counts](computations/joint-projections/stability.py) |
| Count the persistent pairs, then add four for caps at least two | [Finite images and cardinalities](lean/IntervalCertificates/JointCount.lean), [backward trimming under the stated hypotheses](lean/IntervalCertificates/JointCountReverse.lean). The [cap-nine result](computations/joint-projections/reverse-full.json) is computational. |
| Counts through nine and check on the original 35 states | [Count table](computations/joint-projections/stability.json), [prefix check](computations/joint-projections/raw.py) |

### [Gaps in seven-block certificate supports](preprints/seven-block-gaps/paper.pdf)

[LaTeX](preprints/seven-block-gaps/paper.tex) · [Article map](preprints/seven-block-gaps/) · [Enumeration](computations/seven-block-gaps/)

| Claim | Evidence |
|---|---|
| Seven supports and three inclusion-minimal ones | [Triangle](lean/IntervalCertificates/GapShape.lean), [support sets](lean/IntervalCertificates/GapSupports.lean), [projections](lean/IntervalCertificates/GapProjection.lean) |
| Exact condition on real slopes with two barriers | [Conditions](lean/IntervalCertificates/GapConditions.lean) and [gapIff](lean/IntervalCertificates/GapClassification.lean) |
| Five profiles with gaps in the full projection | [Enumeration](computations/seven-block-gaps/check.py) and an optional integer check on all 6,256 gapped words |

The manuscripts in this collection are research drafts. Formal verification is limited to the specified definitions and statements. Independent peer review and an external comparison of the complete formal specification remain open.
