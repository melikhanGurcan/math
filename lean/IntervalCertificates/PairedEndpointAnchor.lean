import IntervalCertificates.PairedRatioExact

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- The extra row (1,1,c,c) has zero contrast. It constrains the centre
   at the left edge of any nontrivial piece, despite its zero cost there. -/

def Cell (c : ℝ) (T : Finset ℝ) (aff : Bool) (l u : ℝ) : Prop :=
  ∃ D N : Line, (aff = true → D.d = 0) ∧ 0 < val D l ∧ 0 < val D u ∧
    Checked (upperCost D N) l u ∧ (∀ t ∈ T, Checked (lowerCost D N t) l u) ∧
    Checked (fun r => (val N r - c*val D r)*(r-1)) l u

def Interior (T : Finset ℝ) := ∀ t ∈ T, 1 < t ∧ t < 2
def threshold (t : ℝ) := val (tangent t) 1

variable {T : Finset ℝ} {l u t c : ℝ} {D N : Line} {aff : Bool} {n : ℕ}

theorem contact (h : Cell c T aff l u) : ContactCell T aff l u := by
  obtain ⟨D,N,b,p,q,f,g,_⟩ := h
  exact ⟨D,N,b,p,q,f,g⟩

theorem contacts (h : Pieces (Cell c T aff) l u n) : Pieces (ContactCell T aff) l u n := by
  induction h with
  | leaf a p => exact .leaf a (contact p)
  | join _ _ p q => exact .join p q

theorem threshold_formula (t : ℝ) : threshold t = (3-2*t)/(2-t)^2 := by
  rw [threshold,atTangent]
  ring

theorem belowOne (a : 1 < t) (b : t < 2) : threshold t < 1 := by
  rw [threshold_formula]
  apply (div_lt_iff₀ (pow_pos (sub_pos.mpr b) 2)).mpr
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr a.ne')]

theorem midpointTest {f : ℝ → ℝ} (h : Checked f l u) :
    0 ≤ 4*f ((l+u)/2) - f l - f u := by
  obtain ⟨A,B,C,g,e⟩ := h
  rw [← e,← e,← e]
  rw [show 4*quad A B C ((l+u)/2) - quad A B C l - quad A B C u =
      2*middle A B C l u by unfold quad middle; ring]
  exact mul_nonneg (by norm_num) g.2.1

theorem anchorLeft (a : 1 < u)
    (h : Checked (fun r => (val N r - c*val D r)*(r-1)) 1 u) :
    c*val D 1 ≤ val N 1 := by
  have z := midpointTest h
  have p : 0 ≤ (u-1)*(val N 1 - c*val D 1) := by
    unfold val at z ⊢
    linarith only [z]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right p (sub_pos.mpr a))

theorem anchorFeasible (a : 1 < u) (h : Cell c T aff 1 u) : c ≤ 1 := by
  obtain ⟨D,N,_,p,_,f,_,g⟩ := h
  have left := checkedValue f le_rfl a.le
  have low := anchorLeft a g
  unfold upperCost at left
  apply le_of_mul_le_mul_right _ p
  linarith only [left,low]

/-- The top row's middle coefficient bounds the left end of the line
    whenever the right end is a contact. -/
theorem anchorTouch (a : 1 < u) (b : u < 2) (m : u ∈ T)
    (h : Cell c T true 1 u) : c ≤ threshold u := by
  obtain ⟨D,N,k,p,_,f,q,g⟩ := h
  have y := (bothZero a b (checkedValue f a.le le_rfl)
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

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
