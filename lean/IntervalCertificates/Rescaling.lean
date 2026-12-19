import IntervalCertificates.Pentagons

/- Positive row scalings preserve the family of cancellation supports.
   This result concerns neither magnitudes nor an inhomogeneous right side. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {R X Y : Type*} [Fintype R]

/-- A normalized nonnegative cancellation with prescribed positive rows. -/
def HasCancellationSupport (row : X → R → ℝ) (S : Finset R) : Prop :=
  ∃ w : R → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, i ∈ S ↔ 0 < w i) ∧ ∀ x, (∑ i, w i * row x i) = 0

private theorem normalizeRescaled {row : X → R → ℝ} {S : Finset R}
    (w : R → ℝ) (nw : ∀ i, 0 ≤ w i) (hw : (∑ i, w i) = 1)
    (sw : ∀ i, i ∈ S ↔ 0 < w i) (d : R → ℝ) (hd : ∀ i, 0 < d i)
    (bal : ∀ x, (∑ i, w i * d i * row x i) = 0) :
    HasCancellationSupport row S := by
  have pos : ∃ i, 0 < w i := by
    by_contra bad
    have hz : (∑ i, w i) = 0 := by
      exact sum_eq_zero fun i _ => le_antisymm
        (le_of_not_gt (fun hi => bad ⟨i,hi⟩)) (nw i)
    exact one_ne_zero (hw.symm.trans hz)
  obtain ⟨j,hj⟩ := pos
  let mass := ∑ i, w i * d i
  have hp : 0 < mass := sum_pos' (fun i _ => mul_nonneg (nw i) (hd i).le)
    ⟨j,mem_univ _,mul_pos hj (hd j)⟩
  refine ⟨fun i => mass⁻¹ * (w i * d i), ?_,?_,?_,?_⟩
  · exact fun i => mul_nonneg (inv_pos.mpr hp).le (mul_nonneg (nw i) (hd i).le)
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  · intro i
    rw [sw i]
    constructor
    · exact fun hi => mul_pos (inv_pos.mpr hp) (mul_pos hi (hd i))
    · intro hi
      refine lt_of_le_of_ne (nw i) ?_
      intro eq
      simp [← eq] at hi
  · intro x
    simp only [mul_assoc (mass⁻¹), ← mul_sum]
    rw [bal, mul_zero]

/-- Surjectivity allows every original test point to be recovered. Each
    direction rescales the weights and divides by their new total mass. -/
theorem rescalingIff (row : X → R → ℝ) (d : R → ℝ) (hd : ∀ i, 0 < d i)
    (f : Y → X) (hf : Function.Surjective f) (S : Finset R) :
    HasCancellationSupport row S ↔ HasCancellationSupport (fun y i => d i * row (f y) i) S := by
  constructor
  · rintro ⟨w,nw,hw,sw,bal⟩
    refine normalizeRescaled w nw hw sw (fun i => (d i)⁻¹)
      (fun i => inv_pos.mpr (hd i)) ?_
    intro y
    refine Eq.trans (sum_congr rfl ?_) (bal (f y))
    intro i _
    rw [mul_assoc, ← mul_assoc (d i)⁻¹, inv_mul_cancel₀ (hd i).ne', one_mul]
  · rintro ⟨w,nw,hw,sw,bal⟩
    refine normalizeRescaled w nw hw sw d hd ?_
    intro x
    obtain ⟨y,rfl⟩ := hf x
    simpa only [mul_assoc] using bal y

end
end IntervalCertificates.Pentagons
