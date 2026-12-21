import IntervalCertificates.GroupGapHeight

/- The normalized bound for a fixed split price, with equality
   conditions. Here x = i/d, y = d/p and t² = 1-u/C. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.PriceScale
noncomputable section

variable {x y t G : ℝ}

theorem residual (x y t G : ℝ) :
    (t^2*(1-t)-(1+t)*G)*(1-(1-t^2)*x) =
      (1+t)*(t^2*(x*(1-t^2)*y*(1-x)-G) +
        (1-t^2)*(1-x)*(x*t^2*(1-y)-G)) +
      t^2*(1-t)*(1-(1+t)*x)^2 := by ring

theorem bound (tp : 0 < t) (th : t < 1) (xp : 0 < x) (xh : x < 1)
    (low : G ≤ x*(1-t^2)*y*(1-x)) (high : G ≤ x*t^2*(1-y)) :
    (1+t)*G ≤ t^2*(1-t) ∧
      ((1+t)*G = t^2*(1-t) → (1+t)*x = 1 ∧ y = t) := by
  have t2 := pow_pos tp 2
  have sp : 0 < 1-t^2 := by
    linarith only [mul_pos (sub_pos.mpr th) (add_pos zero_lt_one tp)]
  have b := mul_pos sp (sub_pos.mpr xh)
  have a := add_pos zero_lt_one tp
  have c := mul_pos t2 (sub_pos.mpr th)
  have guard : 0 < 1-(1-t^2)*x := by
    linarith only [sub_pos.mpr xh,mul_pos t2 xp]
  have first := mul_nonneg t2.le (sub_nonneg.mpr low)
  have second := mul_nonneg b.le (sub_nonneg.mpr high)
  have mix := mul_nonneg a.le (add_nonneg first second)
  have square := mul_nonneg c.le (sq_nonneg (1-(1+t)*x))
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ guard
    rw [residual]
    exact add_nonneg mix square
  intro eq
  have z := residual x y t G
  rw [eq,sub_self,zero_mul] at z
  have ax : (1+t)*x = 1 := by
    by_contra ne
    have strict := mul_pos c (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))
    exact (ne_of_lt (add_pos_of_nonneg_of_pos mix strict)) z
  have gy : x*t^2*(1-y) = G := by
    apply le_antisymm _ high
    by_contra ne
    have strict := mul_pos b (sub_pos.mpr (lt_of_not_ge ne))
    have big := mul_pos a (add_pos_of_nonneg_of_pos first strict)
    exact (ne_of_lt (add_pos_of_pos_of_nonneg big square)) z
  refine ⟨ax,?_⟩
  apply mul_left_cancel₀ (ne_of_gt t2)
  linarith only [eq,congrArg (fun r => (1+t)*r) gy,
    congrArg (fun r => r*(t^2*(1-y))) ax]

/-- Factor the comparison between two positive scale parameters
    after clearing the denominators 1+t and 1+q. -/
theorem difference (q t : ℝ) :
    (1+t)*(q^2*(1-q))-(1+q)*(t^2*(1-t)) =
      (q-t)*(q+t-q^2-t^2-q*t*(q+t)) := by ring

/-- Clear the denominators in the comparison at t=A/B, q=S/B.
    The step S²-A² will be either one or negative one. -/
theorem stepIdentity (A B S : ℝ) :
    (A+S)*(B^2*(A+S)-B*(A^2+S^2)-A*S*(A+S)) =
    (B^2-A*B-A^2)*(A+S)^2 - (S^2-A^2)*(A*(A+S)+B*S) := by ring

/-- The neighboring squared numerator gives a strict improvement.
    For integers A and B the two cases cover all nonzero values
    of B²-AB-A². The hypotheses specify the positive square root. -/
theorem improve {A B S : ℝ} (ap : 0 < A) (bp : 0 < B) (sp : 0 < S)
    (step : (1 ≤ B^2-A*B-A^2 ∧ S^2-A^2 = 1) ∨
      (B^2-A*B-A^2 ≤ -1 ∧ S^2-A^2 = -1)) :
    A^2*(B-A)*(B+S) < S^2*(B-S)*(B+A) := by
  let H := B^2*(A+S)-B*(A^2+S^2)-A*S*(A+S)
  have pos := add_pos ap sp
  have id : (A+S)*H = (B^2-A*B-A^2)*(A+S)^2 - (S^2-A^2)*(A*(A+S)+B*S) :=
    stepIdentity A B S
  have dif : S^2*(B-S)*(B+A)-A^2*(B-A)*(B+S) = (S-A)*H := by
    unfold H
    ring
  apply sub_pos.mp
  rw [dif]
  rcases step with ⟨g,h⟩ | ⟨g,h⟩
  · have inc : 0 < S-A := by
      apply pos_of_mul_pos_right _ pos.le
      linarith only [h]
    apply mul_pos inc
    rcases lt_or_ge B (A+S) with small | big
    · apply pos_of_mul_pos_right _ pos.le
      rw [id,h]
      linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (A+S)),
        mul_pos sp (sub_pos.mpr small)]
    unfold H
    have extra : 0 < 2*B-A-S := by linarith only [big,bp]
    linarith only [mul_nonneg (mul_pos bp pos).le (sub_nonneg.mpr big),
      mul_pos (mul_pos ap sp) extra]
  have dec : 0 < A-S := by
    apply pos_of_mul_pos_right _ pos.le
    linarith only [h]
  have small : 0 < A+S-B := by
    apply pos_of_mul_pos_right _ (add_pos bp sp).le
    linarith only [g,h,mul_pos ap sp]
  have neg : 0 < -H := by
    apply pos_of_mul_pos_right _ pos.le
    rw [mul_neg,id,h]
    linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (A+S)),mul_pos sp small]
  linarith only [mul_pos dec neg]

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.PriceScale
