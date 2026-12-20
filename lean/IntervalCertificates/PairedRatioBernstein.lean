import IntervalCertificates.PairedRatioAffine

/- Quadratic Bernstein certificates. The identity below does not divide by
   the length of a cell, so singleton cells are allowed. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
noncomputable section

def middle (A B C l u : ℝ) : ℝ := A*l*u + B*(l+u)/2 + C

def Bern (A B C l u : ℝ) : Prop :=
  0 ≤ quad A B C l ∧ 0 ≤ middle A B C l u ∧ 0 ≤ quad A B C u

def critical (A B : ℝ) : ℝ := -B/(2*A)

variable {l u r A B C : ℝ}

theorem bernsteinIdentity (A B C l u r : ℝ) :
    (u-l)^2 * quad A B C r =
      (u-r)^2 * quad A B C l + 2*(u-r)*(r-l)*middle A B C l u + (r-l)^2 * quad A B C u := by
  unfold quad middle
  ring

theorem bernsteinSound (h : Bern A B C l u) (a : l ≤ r) (b : r ≤ u) :
    0 ≤ quad A B C r := by
  rcases (a.trans b).eq_or_lt with e|e
  · rw [le_antisymm (b.trans e.ge) a]
    exact h.1
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr e) 2)
  rw [bernsteinIdentity]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h.1)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr b))
      (sub_nonneg.mpr a)) h.2.1)) (mul_nonneg (sq_nonneg _) h.2.2)

/-- A nonzero certified quadratic has no zero strictly inside its cell. -/
theorem interiorZero (h : Bern A B C l u) (a : l < r) (b : r < u)
    (zero : quad A B C r = 0) :
    quad A B C l = 0 ∧ middle A B C l u = 0 ∧ quad A B C u = 0 ∧ ∀ x, quad A B C x = 0 := by
  have p := pow_pos (sub_pos.mpr b) 2
  have q := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr b)) (sub_pos.mpr a)
  have t := pow_pos (sub_pos.mpr a) 2
  have eq := bernsteinIdentity A B C l u r
  rw [zero,mul_zero] at eq
  have i := mul_nonneg p.le h.1
  have j := mul_nonneg q.le h.2.1
  have k := mul_nonneg t.le h.2.2
  have z₁ : quad A B C l = 0 := by
    apply (mul_eq_zero.mp (show (u-r)^2*quad A B C l = 0 by linarith only [eq,i,j,k])).resolve_left p.ne'
  have z₂ : middle A B C l u = 0 := by
    apply (mul_eq_zero.mp (show 2*(u-r)*(r-l)*middle A B C l u = 0 by
      linarith only [eq,i,j,k])).resolve_left q.ne'
  have z₃ : quad A B C u = 0 := by
    apply (mul_eq_zero.mp (show (r-l)^2*quad A B C u = 0 by linarith only [eq,i,j,k])).resolve_left t.ne'
  refine ⟨z₁,z₂,z₃,fun x => ?_⟩
  have e := bernsteinIdentity A B C l u x
  rw [z₁,z₂,z₃,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_pos (sub_pos.mpr (a.trans b)) 2).ne'

/-- One cut at the stationary point suffices when the entire quadratic
    is nonnegative. For nonpositive curvature no cut is required. -/
theorem stationaryCut (ord : l ≤ u) (left : 0 ≤ quad A B C l) (right : 0 ≤ quad A B C u)
    (side : critical A B ≤ l ∨ u ≤ critical A B) : Bern A B C l u := by
  refine ⟨left,?_,right⟩
  unfold quad at left right
  unfold middle
  rcases le_or_gt A 0 with ha|ha
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (u-l))]
  have pos : 0 < 2*A := by linarith
  rcases side with a|a
  · have h : 0 ≤ 2*A*l+B := by linarith [(div_le_iff₀ pos).mp a]
    linarith [mul_nonneg h (sub_nonneg.mpr ord)]
  have h : 2*A*u+B ≤ 0 := by linarith [(le_div_iff₀ pos).mp a]
  linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ord)]

theorem affineSlack {D E : ℝ} (h : Bern A B C l u)
    (left : quad A B C l ≤ quad A D E l) (right : quad A B C u ≤ quad A D E u) :
    Bern A D E l u := by
  refine ⟨h.1.trans left,?_,h.2.2.trans right⟩
  have e := h.2.1
  unfold quad at left right
  unfold middle at e ⊢
  linarith

def linear (s : ℝ) (g p : Line) : ℝ := g.d + p.c - s*p.d
def constant (s : ℝ) (g p : Line) : ℝ := g.c - s*p.c

theorem costPoly (s : ℝ) (g p : Line) (r : ℝ) :
    quad p.d (linear s g p) (constant s g p) r = val g r + val p r * (r-s) := by
  unfold quad linear constant val
  ring

variable {ι : Type*}

def Certificate (s : ι → ℝ) (g : ι → Line) (l u : ℝ) : Prop :=
  ∃ p : Line, ∀ i, Bern p.d (linear (s i) (g i) p) (constant (s i) (g i) p) l u

/-- On a whole supporting interval, only the active row needs a stationary
    cut. All other rows differ from that row by affine slack. -/
theorem oneCut {s : ι → ℝ} {g : ι → Line} (h : Saddle s g l u)
    (a : ∀ r : ℝ, l ≤ r → r ≤ u → ∃ z, ∀ i, 0 ≤ val (g i) r + z*(r-s i)) :
    ∃ t : ℝ, ∀ x y, l ≤ x → x ≤ y → y ≤ u → (t ≤ x ∨ y ≤ t) → Certificate s g x y := by
  obtain ⟨i,j,hi,hj,e,best⟩ := h
  let p := separator (s i) (s j) (g i) (g j)
  let B k := linear (s k) (g k) p
  let C k := constant (s k) (g k) p
  have safe (r : ℝ) (hr : l ≤ r) (hu : r ≤ u) : 0 ≤ quad p.d (B i) (C i) r := by
    obtain ⟨z,sup⟩ := a r hr hu
    unfold B C
    rw [costPoly]
    exact (separatorWorks e (hi.trans hr) (hu.trans hj) (sup i) (sup j)).1
  have low (r : ℝ) (hr : l ≤ r) (hu : r ≤ u) (k : ι) :
      quad p.d (B i) (C i) r ≤ quad p.d (B k) (C k) r := by
    unfold B C
    rw [costPoly,costPoly]
    exact best r hr hu k
  refine ⟨critical p.d (B i),fun x y hx xy hy side => ⟨p,fun k => ?_⟩⟩
  have p₁ := safe x hx (xy.trans hy)
  have p₂ := safe y (hx.trans xy) hy
  exact affineSlack (stationaryCut xy p₁ p₂ side) (low x hx (xy.trans hy) k) (low y (hx.trans xy) hy k)

end
end IntervalCertificates.Acoustic.Paired.Ratio
