# Formal proofs of the interval results

The library targets Lean 4.24.0. Lake reads the toolchain and locked dependency revisions in this folder. Use a clean directory and a trusted toolchain. The first build needs the pinned dependencies and access to the Mathlib cache or enough resources to build them.

```sh
lake exe cache get Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Real.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases Mathlib.Data.Fin.VecNotation Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Rat.BigOperators
lake build
lake env lean Audit.lean
```

The audit prints the axioms of the central results. The local acceptance set is a subset of `propext`, `Classical.choice` and `Quot.sound`. Inspect the hypotheses as well as the output. This check does not compare the statements to an independently specified problem.

[Certificate](IntervalCertificates/Certificate.lean) defines feasibility and cancellation. [Shared](IntervalCertificates/Shared.lean) gives the matrix, weights and support convention. [SharpBase](IntervalCertificates/SharpBase.lean) defines the seven shifts. The [catalogue](../CONTENTS.md) maps results to files. In [Geometry](IntervalCertificates/Geometry.lean), `region` requires the existence of a witness, with strict slack in all 19 rows outside the seven selected rows. A single particular witness need not work over this entire region.

The same build includes the [level set](IntervalCertificates/Closed.lean), [endpoint classification](IntervalCertificates/Support.lean) and [minimum support and uniqueness](IntervalCertificates/Shortest.lean). In these statements, `good (together t) 6` includes optimality at the stated radius. The half-open interval in `uniqueShortest` does not characterize other optimal radii.

For the one-centre family start with [AxisDiagram](IntervalCertificates/AxisDiagram.lean), [GlobalMinima](IntervalCertificates/GlobalMinima.lean), [Multiplicity](IntervalCertificates/Multiplicity.lean) and [Exceptional](IntervalCertificates/Exceptional.lean). For connected chains see [Pentagons](IntervalCertificates/Pentagons.lean), [Counting](IntervalCertificates/Counting.lean) and [Enumeration](IntervalCertificates/Enumeration.lean). The [proof map](../CONTENTS.md) links the main statements to the modules supplying each reduction.

The audit covers 561 selected declarations, including the 27 region statements. The [linear-system theorem](IntervalCertificates/LinearSystem.lean) is the recommended entry point for the chain. The [distribution theorem](IntervalCertificates/Distribution.lean) handles all inclusion-minimal supports. This is a count of selected declarations. It does not measure the fraction of the manuscripts verified.

For variable slopes start with [AllSupports](IntervalCertificates/AllSupports.lean). The definition of a certificate uses equality of the total mass to one. A support is a set of row labels with strictly positive entries. The comparison is with the same labelled matrix at constant slope two.

For the 26-row model see [Conditioning](IntervalCertificates/Conditioning.lean). The exact interval concerns a specified set of tight rows at one optimal witness. Its existence does not force every optimal witness to have identical tight rows.

For independent real slopes, [LocalCells](IntervalCertificates/LocalCells.lean) supplies the transition law. [SharpCells](IntervalCertificates/SharpCells.lean) identifies the exact coordinate relation, first with the other slopes fixed to two and then uniformly in their values. A product of these relations suffices for transport of all supports.

For interval observations, [UncertainDelay](IntervalCertificates/UncertainDelay.lean) treats strict interior witnesses. [ShiftedDelay](IntervalCertificates/ShiftedDelay.lean) and [BoxDual](IntervalCertificates/BoxDual.lean) prove exact radius feasibility and dual attainment. The minimum sizes under changing contact patterns use a [separate finite calculation](../computations/delay-uncertainty/).

[ShiftMinimum](IntervalCertificates/ShiftMinimum.lean) proves sharp minimum sizes on the positive-displacement domain. [AllShortest](IntervalCertificates/AllShortest.lean) characterizes the shortest total certificates, including ties. [OptimalSegment](IntervalCertificates/OptimalSegment.lean) compares the complete sets of primal solutions.

[BoxCount](IntervalCertificates/BoxCount.lean) counts all supports. [BoxCountExtrema](IntervalCertificates/BoxCountExtrema.lean) characterizes the two largest values, and [BoxCountSpectrum](IntervalCertificates/BoxCountSpectrum.lean) supplies all attainable counts.

For chains, [Collision](IntervalCertificates/Collision.lean) and [PrefixBarrier](IntervalCertificates/PrefixBarrier.lean) treat real slopes. [AutomatonPaths](IntervalCertificates/AutomatonPaths.lean) gives both directions of the real-path correspondence. [AutomatonCount](IntervalCertificates/AutomatonCount.lean) relates the cardinality to lexical representatives. [AutomatonReduction](IntervalCertificates/AutomatonReduction.lean) states the refinement criterion for the ten-state table. [MachineRefinement](IntervalCertificates/MachineRefinement.lean) supplies the relation and proves the recurrence for all lengths. [MachineMinimal](IntervalCertificates/MachineMinimal.lean) proves lower bounds for both machines. An independent finite minimization uses the [program](../computations/support-languages/). [LanguageCounts](IntervalCertificates/LanguageCounts.lean) concerns the explicit counting table.

[RealThreshold](IntervalCertificates/RealThreshold.lean) proves the sharp threshold over real certificates. Its proof includes the [reverse update](IntervalCertificates/ReverseCosts.lean), [path witnesses](IntervalCertificates/ReverseSweep.lean) and [sixteen-state recurrence](IntervalCertificates/ProjectionBound.lean). [GapClassification](IntervalCertificates/GapClassification.lean) includes the separate seven-block model.

For the synthetic acoustic application, start with [AcousticCover](IntervalCertificates/AcousticCover.lean), [AcousticCounts](IntervalCertificates/AcousticCounts.lean) and [AcousticGrid](IntervalCertificates/AcousticGrid.lean). The first two treat finite masks and unions over shared scenarios. The third proves a rounding property for four types of strips. See the [article map](../preprints/acoustic-catalogues/) for the physical assumptions and the parts still justified in writing.

[ArrivalBands](IntervalCertificates/ArrivalBands.lean) eliminates the emission time and [ArrivalCatalogues](IntervalCertificates/ArrivalCatalogues.lean) proves the grid criterion. [PeakCounts](IntervalCertificates/PeakCounts.lean) and [PeakWitness](IntervalCertificates/PeakWitness.lean) verify the example, including all boundary shifts allowing four sites. [PartialCoverage](IntervalCertificates/PartialCoverage.lean) and [FrozenCoverage](IntervalCertificates/FrozenCoverage.lean) prove a packing criterion and a stopping rule under fixed masks. [TimingSpread](IntervalCertificates/TimingSpread.lean) proves the common-shift equivalence. Measurement extraction and synthetic comparisons are separate calculations.

For the two receiver budgets, [BudgetPhysical](IntervalCertificates/BudgetPhysical.lean) gives the exact separated count formula from the scheduled arrival equations. [BudgetResources](IntervalCertificates/BudgetResources.lean) connects graph statistics to realizable schedules. [IsolatedSharp](IntervalCertificates/IsolatedSharp.lean) gives sharp window and site costs for several runs. [IsolatedInverse](IntervalCertificates/IsolatedInverse.lean) treats specified target sets in the central interval.

[ShiftConsensus](IntervalCertificates/ShiftConsensus.lean) proves an endpoint scan with mandatory events and a positive quota. [ShiftRobust](IntervalCertificates/ShiftRobust.lean) keeps the selected events and displacement fixed across tests. [ShiftRounding](IntervalCertificates/ShiftRounding.lean) gives the sharp quarter-sample loss when lag errors are bounded by half a sample.

[ClockSystem](IntervalCertificates/ClockSystem.lean) projects the expanded system onto the original coordinates. [ClockLabels](IntervalCertificates/ClockLabels.lean) counts the resulting labelled supports and [ClockExtrema](IntervalCertificates/ClockExtrema.lean) gives the two largest counts for parallel paths. The general network extension has a written proof.

[PrescribedProjection](IntervalCertificates/PrescribedProjection.lean) realizes every prescribed subset of the first $k$ positive counts on both all and inclusion-minimal supports at the sharp common length. [PrescribedRange](IntervalCertificates/PrescribedRange.lean) includes the possibilities containing zero. [PrescribedContrast](IntervalCertificates/PrescribedContrast.lean) exhibits the shortest input on which the two projections differ.
