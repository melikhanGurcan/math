import IntervalCertificates.ShiftRobust

namespace IntervalCertificates.Acoustic.Consensus
open Finset
variable {I : Type}

/-- If the quantizer preserves order and commutes with translation
    by the allowed span, no feasible subset can be lost. -/
theorem quantized (x : I → ℝ) (M : Finset I) (b : ℕ) (r : ℝ)
    (Q : ℝ → ℝ) (mono : Monotone Q)
    (period : ∀ t, Q (t+4*r) = Q t + 4*r)
    (h : Fit 0 x M b r) : Fit 0 (Q ∘ x) M b r := by
  obtain ⟨s,m,c,d,h⟩ := h
  refine ⟨s,m,c,Q (d-2*r)+2*r,?_⟩
  intro i hi
  have t := (alignedIff ..).mp (h i hi)
  simp only [Pi.zero_apply,sub_zero] at t
  have a := mono (show d-2*r ≤ x i by linarith)
  have z := mono (show x i ≤ d-2*r + 4*r by linarith)
  rw [period] at z
  apply (alignedIff ..).mpr
  simp only [Function.comp_apply,Pi.zero_apply,sub_zero]
  constructor <;> linarith

/-- Nearest-sample errors can cost at most a quarter sample in the
    common adjustment radius, even under mandatory events and quotas. -/
theorem quarterBound (x : I → ℝ) (M : Finset I) (b : ℕ) (r : ℝ)
    (Q : ℝ → ℝ) (rounding : ∀ t, |Q t - t| ≤ 1/2)
    (h : Fit 0 (Q ∘ x) M b r) : Fit 0 x M b (r+1/4) := by
  rw [show r+1/4 = r+(1/2)/2 by ring]
  apply changeOfLags _ _ _ _ _ _ _ _ _ h
  intro i
  simp only [Pi.zero_apply,sub_zero,Function.comp_apply]
  rw [abs_sub_comm]
  exact rounding _

/-- At half-even ties, the two lags -1/2 and 17/2 round to 0 and 8.
    The full loss of a quarter sample occurs at this positive radius. -/
theorem tightPair (r : ℝ) :
    ((∃ d, Aligned 0 0 d r ∧ Aligned 0 8 d r) ↔ 2 ≤ r) ∧
    ((∃ d, Aligned 0 (-1/2) d r ∧ Aligned 0 (17/2) d r) ↔ 9/4 ≤ r) := by
  simp only [alignedIff]
  constructor <;> constructor
  · rintro ⟨d,⟨a,b⟩,c,e⟩
    linarith
  · intro h
    exact ⟨4,by constructor <;> constructor <;> linarith⟩
  · rintro ⟨d,⟨a,b⟩,c,e⟩
    linarith
  · intro h
    exact ⟨4,by constructor <;> constructor <;> linarith⟩

end IntervalCertificates.Acoustic.Consensus
