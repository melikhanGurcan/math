import IntervalCertificates.PairedRatioComplete

/- A family of contacts between a common upper bound and distinct lower
   bounds. Denominator clearing allows both affine and fractional choices. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

def Checked (f : ℝ → ℝ) (l u : ℝ) : Prop :=
  ∃ A B C, Bern A B C l u ∧ ∀ r, quad A B C r = f r

def upperCost (D N : Line) (r : ℝ) := val D r + val N r*(r-2)

def lowerCost (D N : Line) (t r : ℝ) :=
  val D r * (((t-1)^2 + 1 - r)/(2-t)^2) + val N r * (r-1)

/-- We need only the upper row and the rows of contact. Additional
    constraints, including a row attaining the target, preserve the bound. -/
def ContactCell (T : Finset ℝ) (aff : Bool) (l u : ℝ) : Prop :=
  ∃ D N : Line, (aff = true → D.d = 0) ∧ 0 < val D l ∧ 0 < val D u ∧
    Checked (upperCost D N) l u ∧ ∀ t ∈ T, Checked (lowerCost D N t) l u

variable {l u t : ℝ} {D N : Line} {f : ℝ → ℝ}

theorem checkedValue (h : Checked f l u) (x : l ≤ t) (y : t ≤ u) : 0 ≤ f t := by
  obtain ⟨_,_,_,a,b⟩ := h
  rw [← b]
  exact bernsteinSound a x y

theorem checkedInteriorZero (h : Checked f l u) (x : l < t) (y : t < u)
    (z : f t = 0) (r : ℝ) : f r = 0 := by
  obtain ⟨_,_,_,a,b⟩ := h
  rw [← b] at z ⊢
  exact (interiorZero a x y z).2.2.2 r

theorem contactIdentity (D N : Line) {t : ℝ} (ht : t < 2) (r : ℝ) :
    (2-r)*lowerCost D N t r + (r-1)*upperCost D N r =
      val D r * (r-t)^2 / (2-t)^2 := by
  have h : (2-t)^2 ≠ 0 := (pow_pos (sub_pos.mpr ht) 2).ne'
  have e := div_mul_cancel₀ ((t-1)^2 + 1 - r) h
  apply (eq_div_iff h).mpr
  unfold lowerCost upperCost
  rw [add_mul,mul_assoc (2-r),add_mul,mul_assoc (val D r), e]
  ring

theorem bothZero (ht : 1 < t) (hu : t < 2)
    (p : 0 ≤ upperCost D N t) (q : 0 ≤ lowerCost D N t t) :
    upperCost D N t = 0 ∧ lowerCost D N t t = 0 := by
  have h := contactIdentity D N hu t
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at h
  have a := sub_pos.mpr ht
  have b := sub_pos.mpr hu
  constructor
  · exact le_antisymm (by
      by_contra! bad
      linarith only [mul_pos a bad,mul_nonneg b.le q,h]) p
  exact le_antisymm (by
    by_contra! bad
    linarith only [mul_pos b bad,mul_nonneg a.le p,h]) q

theorem forcedCut {T : Finset ℝ} {aff : Bool} (c : ContactCell T aff l u)
    (mem : t ∈ T) (ht : 1 < t) (hu : t < 2) (x : l < t) (y : t < u) : False := by
  obtain ⟨D,N,_,pos,_,top,low⟩ := c
  have bot := low t mem
  have z := bothZero ht hu (checkedValue top x.le y.le) (checkedValue bot x.le y.le)
  have e := contactIdentity D N hu l
  rw [checkedInteriorZero top x y z.1,checkedInteriorZero bot x y z.2,
    mul_zero,mul_zero,add_zero] at e
  exact (div_pos (mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr x.ne)))
    (pow_pos (sub_pos.mpr hu) 2)).ne e

/-- An affine centre cannot span two contacts, even as endpoints.
    Evaluate the upper quadratic to the right of both zeros. -/
theorem affineEndpoints {T : Finset ℝ} (c : ContactCell T true l u) (order : l < u)
    (left : l ∈ T) (right : u ∈ T) (lo : 1 < l) (hi : u < 2) : False := by
  obtain ⟨D,N,aff,pos,_,top,low⟩ := c
  have x := (bothZero lo (order.trans hi) (checkedValue top le_rfl order.le)
    (checkedValue (low l left) le_rfl order.le)).1
  have y := (bothZero (lo.trans order) hi (checkedValue top order.le le_rfl)
    (checkedValue (low u right) order.le le_rfl)).1
  obtain ⟨A,B,C,h,b⟩ := top
  have e := bernsteinIdentity A B C l u 2
  rw [b,b,x,b,y,mul_zero,mul_zero,zero_add,add_zero] at e
  have p : upperCost D N 2 = val D l := by simp [upperCost,val,aff rfl]
  rw [p] at e
  have bad := mul_pos (pow_pos (sub_pos.mpr order) 2) pos
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2)
      (sub_neg.mpr hi)) (sub_pos.mpr (order.trans hi))).le h.2.1
  exact (not_le_of_gt bad) (e.trans_le neg)

end
end IntervalCertificates.Acoustic.Paired.Ratio
