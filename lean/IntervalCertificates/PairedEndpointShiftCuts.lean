import IntervalCertificates.PairedEndpointShift

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Obstructions persist under the ratio change, even though arbitrary
   certificates for the changed rows need not pass the old checks. -/

variable {s : ℝ → ℝ} {T : Finset ℝ} {l u t c : ℝ} {D N : Line} {aff : Bool} {n : ℕ}

theorem shiftCut (ok : Admissible T s) (h : Shifted s c T aff l u)
    (m : t ∈ T) (x : l < t) (y : t < u) : False := by
  obtain ⟨D,N,_,p,_,f,g,_⟩ := h
  obtain ⟨_,a,b⟩ := ok t m
  have bot := g t m
  have z := touch a b (checkedValue f x.le y.le) (checkedValue bot x.le y.le)
  have e := balance D N b (s t) l
  rw [checkedInteriorZero f x y z.1,checkedInteriorZero bot x y z.2,
    mul_zero,mul_zero,add_zero] at e
  exact (mul_pos (sub_pos.mpr (a.trans b))
    (div_pos (mul_pos p (sq_pos_of_ne_zero (sub_ne_zero.mpr x.ne)))
      (pow_pos (sub_pos.mpr b) 2))).ne e

theorem shiftSpan (ok : Admissible T s) (h : Shifted s c T true l u) (order : l < u)
    (left : l ∈ T) (right : u ∈ T) : False := by
  obtain ⟨D,N,aff,pos,_,top,low,_⟩ := h
  obtain ⟨_,a,b⟩ := ok l left
  obtain ⟨_,d,hi⟩ := ok u right
  have x := (touch a b (checkedValue top le_rfl order.le)
    (checkedValue (low l left) le_rfl order.le)).1
  have y := (touch d hi (checkedValue top order.le le_rfl)
    (checkedValue (low u right) order.le le_rfl)).1
  obtain ⟨A,B,C,g,f⟩ := top
  have e := bernsteinIdentity A B C l u 2
  rw [f,f,x,f,y,mul_zero,mul_zero,zero_add,add_zero] at e
  have p : upperCost D N 2 = val D l := by simp [upperCost,val,aff rfl]
  rw [p] at e
  have bad := mul_pos (pow_pos (sub_pos.mpr order) 2) pos
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2)
      (sub_neg.mpr hi)) (sub_pos.mpr (order.trans hi))).le g.2.1
  exact (not_le_of_gt bad) (e.trans_le neg)

theorem shiftAnchor (ok : Admissible T s) (a : 1 < u) (m : u ∈ T)
    (h : Shifted s c T true 1 u) : c ≤ threshold u := by
  obtain ⟨D,N,k,p,_,f,q,g⟩ := h
  obtain ⟨_,d,b⟩ := ok u m
  have y := (touch d b (checkedValue f a.le le_rfl)
    (checkedValue (q u m) a.le le_rfl)).1
  have z := midpointTest f
  have const (r : ℝ) : val D r = val D 1 := by simp [val,k rfl]
  have w : 0 ≤ 2*val D 1 + val N 1*(u-2) - val N u := by
    unfold upperCost at z
    rw [const ((1+u)/2),const u] at z
    unfold val at z ⊢
    linarith only [z]
  unfold upperCost at y
  rw [const u] at y
  have pos := pow_pos (sub_pos.mpr b) 2
  have e : val N 1*(2-u)^2 ≤ val D 1*(3-2*u) := by
    linarith only [mul_nonneg (sub_pos.mpr b).le w,y]
  rw [threshold_formula]
  apply (le_div_iff₀ pos).mpr
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right (anchorLeft a g) pos.le,e]

theorem shiftPossible (h : Pieces (Shifted s c T aff) 1 2 n) : c ≤ 1 := by
  obtain ⟨u,a,⟨D,N,_,p,_,f,_,g⟩,_⟩ := firstLeaf h (by norm_num)
  have left := checkedValue f le_rfl a.le
  have low := anchorLeft a g
  unfold upperCost at left
  apply le_of_mul_le_mul_right _ p
  linarith only [left,low]

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
