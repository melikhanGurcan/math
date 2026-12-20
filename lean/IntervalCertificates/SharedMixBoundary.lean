import IntervalCertificates.SharedMixClock

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock

/-- Centre the shift range at zero. The two outer time lines meet at
    zero. The middle time line has a strictly positive intercept. -/
def obstructs (p q r T e b : ℝ) :=
    (∃ x z : ℝ, -T ≤ x ∧ x ≤ T ∧ |z-p*x| ≤ e ∧ |z-(q*x+b)| ≤ e) ∧
    (∃ x z : ℝ, -T ≤ x ∧ x ≤ T ∧ |z-r*x| ≤ e ∧ |z-(q*x+b)| ≤ e) ∧
    (∃ x z : ℝ, -T ≤ x ∧ x ≤ T ∧ |z-p*x| ≤ e ∧ |z-r*x| ≤ e) ∧
    ¬ ∃ x z : ℝ, -T ≤ x ∧ x ≤ T ∧ |z-p*x| ≤ e ∧ |z-r*x| ≤ e ∧ |z-(q*x+b)| ≤ e

/-- Exact obstruction for arbitrary distinct slopes, arbitrarily short
    nontrivial shift ranges and any common radius, including zero. -/
theorem distinctSlopes {p q r T e : ℝ} (pq : p < q) (qr : q < r)
    (pos : 0 < T) (radius : 0 ≤ e) :
    ∃ b, 2*e < b ∧ obstructs p q r T e b := by
  have l : 0 < q-p := sub_pos.mpr pq
  have h : 0 < r-q := sub_pos.mpr qr
  let k := min (T * (q-p)) (T * (r-q))
  have good : 0 < k := lt_min (mul_pos pos l) (mul_pos pos h)
  let v := k / (q-p)
  let w := k / (r-q)
  have vl : 0 ≤ v := div_nonneg good.le l.le
  have wl : 0 ≤ w := div_nonneg good.le h.le
  have vh : v ≤ T := (div_le_iff₀ l).mpr (min_le_left _ _)
  have wh : w ≤ T := (div_le_iff₀ h).mpr (min_le_right _ _)
  have ve : (q-p)*v = k := mul_div_cancel₀ _ l.ne'
  have we : (r-q)*w = k := mul_div_cancel₀ _ h.ne'
  refine ⟨2*e+k,by linarith,?_,?_,?_,?_⟩
  · refine ⟨-v,p*(-v)+e,by linarith,by linarith,?_,?_⟩ <;>
      apply abs_le.mpr <;> constructor <;> linarith
  · refine ⟨w,r*w+e,by linarith,wh,?_,?_⟩ <;>
      apply abs_le.mpr <;> constructor <;> linarith
  · exact ⟨0,0,by linarith,pos.le,by simpa using radius,by simpa using radius⟩
  rintro ⟨x,z,_,_,left,right,middle⟩
  have high := (abs_le.mp middle).1
  rcases le_total x 0 with sign|sign
  · have bad := mul_le_mul_of_nonpos_right qr.le sign
    linarith [(abs_le.mp right).2]
  have bad := mul_le_mul_of_nonneg_right pq.le sign
  linarith [(abs_le.mp left).2]

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock
