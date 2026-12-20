import IntervalCertificates.PairedSlice

/- An attaining schedule fixes a candidate difference and a count ratio.
   Test two intervals using independent translations of both centres. -/
namespace IntervalCertificates.Acoustic.Paired.Tilt

open Slice

theorem translate (n m v w a b r s : ℝ) :
    cost n m v w (a+s) (b+s) r = cost n m v w a b r + s*(r*m-n) := by
  unfold cost
  ring

theorem atPivot {n m v w a b : ℝ} (hm : 0 < m)
    (ha : v=a*n) (hb : w=b*m) (s : ℝ) :
    cost n m v w (a+s) (b+s) (n/m) = 0 := by
  rw [translate, div_mul_cancel₀ _ hm.ne', ha, hb]
  unfold cost
  ring

theorem between {n m v w a b L U r : ℝ} (l : L ≤ r) (u : r ≤ U)
    (left : 0 ≤ cost n m v w a b L) (right : 0 ≤ cost n m v w a b U) :
    0 ≤ cost n m v w a b r := by
  unfold cost at *
  rcases le_total 0 (b*m-w) with h | h
  · exact left.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l h))
  exact right.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right u h))

theorem oneInterval {n m v w a b L U s : ℝ} (hn : 0 < n) (hm : 0 < m)
    (l : L ≤ n/m) (u : n/m ≤ U)
    (left : 0 ≤ cost n m v w (a+s) (b+s) L)
    (right : 0 ≤ cost n m v w (a+s) (b+s) U) :
    a-b ≤ v/n-w/m := by
  have z := between l u left right
  rw [atCounts hn hm] at z
  have h := nonneg_of_mul_nonneg_right z hn
  linarith

/-- The same four scalar inequalities work with a split at any k. -/
theorem twoIntervals {n m v w a b L k U s t : ℝ} (hn : 0 < n) (hm : 0 < m)
    (l : L ≤ n/m) (u : n/m ≤ U)
    (outerL : 0 ≤ cost n m v w (a+s) (b+s) L)
    (innerL : 0 ≤ cost n m v w (a+s) (b+s) k)
    (innerU : 0 ≤ cost n m v w (a+t) (b+t) k)
    (outerU : 0 ≤ cost n m v w (a+t) (b+t) U) :
    a-b ≤ v/n-w/m := by
  rcases le_total (n/m) k with h | h
  · exact oneInterval hn hm l h outerL innerL
  exact oneInterval hn hm h u innerU outerU

variable {ι : Type*}

/-- The pivot is feasible and both its means are used as centres. -/
theorem optimal (n m v w : ι → ℝ) (i : ι) (a b L U s t : ℝ)
    (ha : v i=a*n i) (hb : w i=b*m i)
    (range : ∀ j, 0 < n j ∧ 0 < m j ∧ L ≤ n j/m j ∧ n j/m j ≤ U)
    (four : ∀ j,
      0 ≤ cost (n j) (m j) (v j) (w j) (a+s) (b+s) L ∧
      0 ≤ cost (n j) (m j) (v j) (w j) (a+s) (b+s) (n i/m i) ∧
      0 ≤ cost (n j) (m j) (v j) (w j) (a+t) (b+t) (n i/m i) ∧
      0 ≤ cost (n j) (m j) (v j) (w j) (a+t) (b+t) U) :
    v i/n i-w i/m i = a-b ∧ ∀ j, a-b ≤ v j/n j-w j/m j := by
  constructor
  · obtain ⟨x,y,_⟩ := range i
    rw [ha,hb,mul_div_cancel_right₀ _ x.ne',mul_div_cancel_right₀ _ y.ne']
  intro j
  obtain ⟨x,y,l,u⟩ := range j
  obtain ⟨p,q,r,h⟩ := four j
  exact twoIntervals x y l u p q r h

/-- At a strict interior pivot, the attaining row forces the translation
    on the left to be nonpositive, and that on the right nonnegative. -/
theorem directions {n m v w a b L U s t : ℝ} (hm : 0 < m)
    (ha : v=a*n) (hb : w=b*m) (l : L < n/m) (u : n/m < U)
    (left : 0 ≤ cost n m v w (a+s) (b+s) L)
    (right : 0 ≤ cost n m v w (a+t) (b+t) U) :
    s ≤ 0 ∧ 0 ≤ t := by
  have x : L*m-n < 0 := sub_neg.mpr ((lt_div_iff₀ hm).mp l)
  have y : 0 < U*m-n := sub_pos.mpr ((div_lt_iff₀ hm).mp u)
  rw [translate,ha,hb] at left right
  unfold cost at left right
  constructor
  · by_contra h
    linarith [mul_neg_of_pos_of_neg (lt_of_not_ge h) x]
  by_contra h
  linarith [mul_neg_of_neg_of_pos (lt_of_not_ge h) y]

/-- Opposite translations at the pivot require the untranslated inequality. -/
theorem zeroNecessary {x d s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t)
    (a : 0 ≤ x+s*d) (b : 0 ≤ x+t*d) : 0 ≤ x := by
  rcases le_total 0 d with h | h
  · linarith [mul_nonpos_of_nonpos_of_nonneg hs h]
  linarith [mul_nonpos_of_nonneg_of_nonpos ht h]

/-- For an oriented translation z ≥ 0, one tight outer row with
    positive slope proves that the proposed shift is the smallest.
    A zero shift needs no such row. -/
theorem least {E D : ι → ℝ} {z s : ℝ} (hs : 0 ≤ s)
    (tight : z=0 ∨ ∃ j, 0 < D j ∧ E j+z*D j=0)
    (feasible : ∀ j, 0 ≤ E j+s*D j) : z ≤ s := by
  rcases tight with h | ⟨j,d,h⟩
  · rwa [h]
  exact le_of_mul_le_mul_right (by linarith [feasible j]) d

/-- Given the outer minimum shift and an unshifted pivot bound, testing
    the pivot there is necessary and sufficient for this side. -/
theorem shiftTest (E D P F : ι → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (outer : ∀ j, 0 ≤ E j+z*D j)
    (tight : z=0 ∨ ∃ j, 0 < D j ∧ E j+z*D j=0)
    (pivot : ∀ j, 0 ≤ P j) :
    (∃ s, 0 ≤ s ∧ (∀ j, 0 ≤ E j+s*D j) ∧ (∀ j, 0 ≤ P j+s*F j)) ↔
      ∀ j, 0 ≤ P j+z*F j := by
  constructor
  · rintro ⟨s,hs,valid,both⟩ j
    have lower := least hs tight valid
    rcases le_total 0 (F j) with h | h
    · exact add_nonneg (pivot j) (mul_nonneg hz h)
    exact (both j).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right lower h))
  intro h
  exact ⟨z,hz,outer,h⟩

end IntervalCertificates.Acoustic.Paired.Tilt
