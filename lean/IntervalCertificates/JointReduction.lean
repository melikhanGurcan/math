import IntervalCertificates.JointShadow

/- The two tag projections have no spurious transitions or lost continuations.
   Explicitly keep the cost-zero absent prefix separate. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
open Automaton

theorem startRefinement : ∀ z : Bool, ∀ j,
    (∃ v, (z = true → v = 0) ∧ tagged (first v) j) ↔ z = false ∧ j.val < 7 := by
  decide +kernel

theorem absentFirst : ∀ v, first v = 0 ↔ v = 0 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem absentNext : ∀ i d b v, stepB d (vertex i) b v = true →
    (next i d b v = 0 ↔ i = 0 ∧ b = false) := by decide +kernel

theorem absentLoop : ∀ d, stepB d (vertex 0) false 0 = true := by decide +kernel

theorem allOutput : ∀ i, vertex i ≠ 0 ↔
    ∃ j, j.val < 4 ∧ available 2 j ∧ tagged i j := by decide +kernel

theorem minimalOutput : ∀ i, (vertex i ≠ 0 ∧ ∀ u, seen i u true → u = 0) ↔
    ∃ j, 4 ≤ j.val ∧ available 2 j ∧ tagged i j := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem tagNext : ∀ i d b j,
    (∃ v, stepB d (vertex i) b v = true ∧ tagged (next i d b v) j) ↔
    ((i = 0 ∧ (codes d j).testBit 1 = true ∧ b = true) ∨
    (∃ l, tagged i l ∧ link d l j b)) := by
  intro i
  fin_cases i <;> decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
