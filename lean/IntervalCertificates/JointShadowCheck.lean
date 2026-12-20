import IntervalCertificates.JointShadow
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
open Automaton
set_option maxHeartbeats 12000000 in
theorem seenNext : ∀ i d b v, stepB d (vertex i) b v = true → ∀ u t,
    seen (next i d b v) u t ↔ (inside u v ∧ ∃ k a e,
      seen i k a ∧ (e = true → b = true) ∧ stepB d k e u = true ∧
      (t = false ↔ a = false ∧ inside v u ∧ (b = true → e = true))) := by
  intro i
  fin_cases i <;> decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
