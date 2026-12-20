import IntervalCertificates.PairedEndpointExact

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- The width of the initial interval for the supporting pair formed by
   the anchor and upper row, measured from ratio one. -/

def factor (t : ℝ) : ℝ := 1/(2-t)^2
def height (t : ℝ) : ℝ := (t-1)^2 * factor t
def width (t c : ℝ) : ℝ := height t / (factor t - c)

variable {t c : ℝ}

theorem scaleIdentities (b : t < 2) :
    threshold t = 1 - height t ∧
    threshold t = factor t - 2*(t-1)*factor t ∧
    factor t - (t-1)*factor t = 1/(2-t) := by
  have h := sub_pos.mpr b
  have e : factor t * (2-t)^2 = 1 := div_mul_cancel₀ _ (pow_pos h 2).ne'
  have f : threshold t = (3-2*t)*factor t := by
    rw [threshold_formula]
    unfold factor; ring
  refine ⟨?_,?_,?_⟩
  · unfold height
    linarith only [e,f]
  · linarith only [f]
  apply (eq_div_iff h.ne').mpr
  linarith only [e]

theorem crossesBeforeContact (a : 1 < t) (b : t < 2) (ok : c ≤ 1) :
    0 < factor t - c ∧ 0 < width t c ∧ width t c < t-1 := by
  have h := sub_pos.mpr b
  have v : 0 < factor t := div_pos zero_lt_one (pow_pos h 2)
  have p : 1 < 1/(2-t) := (lt_div_iff₀ h).mpr (by linarith)
  have k := (scaleIdentities b).2.2
  have pos := mul_pos (sub_pos.mpr a) v
  have bound : (t-1)*factor t < factor t - c := by linarith only [p,k,ok]
  have den := pos.trans bound
  refine ⟨den,div_pos (mul_pos (pow_pos (sub_pos.mpr a) 2) v) den,?_⟩
  apply (div_lt_iff₀ den).mpr
  unfold height
  linarith only [mul_lt_mul_of_pos_left bound (sub_pos.mpr a)]

theorem halfWidth (a : 1 < t) (b : t < 2) (ok : c ≤ 1) :
    width t c ≤ (t-1)/2 ↔ c ≤ threshold t := by
  have den := (crossesBeforeContact a b ok).1
  rw [width, div_le_iff₀ den,(scaleIdentities b).2.1]
  unfold height
  constructor
  · intro e
    apply le_of_mul_le_mul_left _ (sub_pos.mpr a)
    linarith only [e]
  intro e
  linarith only [mul_le_mul_of_nonneg_left e (sub_pos.mpr a).le]

/-- In the economical regime the anchor segment ends in the first
    half of the gap. Its common quadratic has no strict interior minimum. -/
theorem switchFacts (a : 1 < t) (b : t < 2) (ok : c ≤ 1) :
    threshold t = 1 - height t ∧
    0 < width t c ∧ width t c < t-1 ∧
    (width t c ≤ (t-1)/2 ↔ c ≤ threshold t) ∧
    (c ≤ threshold t → ∀ x : ℝ, 0 ≤ x → x ≤ width t c → 0 ≤ (1-c) + 2*c*x) := by
  obtain ⟨_,p,q⟩ := crossesBeforeContact a b ok
  have w := halfWidth a b ok
  refine ⟨(scaleIdentities b).1,p,q,w,?_⟩
  intro low x hx xe
  rcases le_total 0 c with pos|neg
  · exact add_nonneg (sub_nonneg.mpr ok) (mul_nonneg (mul_nonneg (by norm_num) pos) hx)
  have e : 0 ≤ 1-2*x := by linarith only [xe,w.mpr low,b]
  linarith only [mul_nonpos_of_nonpos_of_nonneg neg e]

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
