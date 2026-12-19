import IntervalCertificates.Certificate
import Mathlib.Data.Rat.BigOperators

namespace IntervalCertificates

variable {I J : Type} [Fintype I] [Fintype J]

def castVec {α : Type} (a : α → ℚ) : α → ℝ := fun i => (a i : ℝ)

def realRows (M : I → J → ℚ) : I → J → ℝ := fun i => castVec (M i)

def checkQ (M : I → J → ℚ) (b w : I → ℚ) (r : ℚ) (x : J → ℚ) (l : I → ℚ) : Bool :=
  decide ((0 ≤ r ∧ ∀ i, dot (M i) x ≤ b i + r * w i) ∧
    (r = 0 ∨ ((∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * M i j = 0)) ∧ dot l w = 1 ∧ -dot l b = r))

variable {M : I → J → ℚ} {b w l : I → ℚ} {r : ℚ} {x : J → ℚ}

theorem checkQ_iff : checkQ M b w r x l = true ↔ Accept M b w r x l := by
  simp only [checkQ, decide_eq_true_eq, Accept, Feasible, Cancels]

theorem castDot (a c : I → ℚ) : dot (castVec a) (castVec c) = ((dot a c : ℚ) : ℝ) := by
  simp [dot, castVec, Rat.cast_sum]

omit [Fintype I] in
theorem castFeasible : Feasible (realRows M) (castVec b) (castVec w) (r : ℝ) (castVec x) ↔
    Feasible M b w r x := by
  unfold Feasible realRows
  simp only [castDot, castVec]
  norm_cast

omit [Fintype J] in
theorem castCancels : Cancels (realRows M) (castVec l) ↔ Cancels M l := by
  unfold Cancels realRows castVec
  norm_cast

theorem checkQ_sound (h : checkQ M b w r x l = true) :
    Optimal (realRows M) (castVec b) (castVec w) (r : ℝ) (castVec x) := by
  have ha := checkQ_iff.mp h
  apply acceptSound (l := castVec l)
  refine ⟨castFeasible.mpr ha.1, ?_⟩
  rcases ha.2 with hz | ⟨hc, hn, hv⟩
  · left
    exact_mod_cast hz
  · right
    refine ⟨castCancels.mpr hc, ?_, ?_⟩
    · rw [castDot, hn, Rat.cast_one]
    · rw [castDot]
      exact_mod_cast hv

theorem hardQ_sound (h : HardRay M b w l) :
    ¬ ∃ t y, Feasible (realRows M) (castVec b) (castVec w) t y := by
  apply hardImpossible (l := castVec l)
  refine ⟨castCancels.mpr h.1, ?_, ?_⟩
  · rw [castDot, h.2.1, Rat.cast_zero]
  · rw [castDot]
    exact_mod_cast h.2.2

end IntervalCertificates
