import IntervalCertificates.GroupGapRun
import Mathlib.Tactic.Ring

/- Numerical part of the gap-height bound. The two hypotheses
   compare the floor optimum to the larger graph and to the cheaper
   extensions of the smaller graph. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
noncomputable section

theorem height {b d s a C G p : ℝ}
    (ls : 0 < s) (sm : s < d) (db : d < b) (bp : b ≤ p) (c : 0 ≤ C)
    (large : G ≤ (d-s)*a) (small : b*G ≤ s*(b-d)*(C-a)) :
    d*(p-s)*G ≤ (p-d)*s*(d-s)*C := by
  have u := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr sm.le)
  have v := mul_le_mul_of_nonneg_left large
    (mul_nonneg ls.le (sub_nonneg.mpr db.le))
  have first : d*(b-s)*G ≤ (b-d)*s*(d-s)*C := by linarith only [u,v]
  have k : (b-d)*(p-s) ≤ (p-d)*(b-s) := by
    linarith only [mul_nonneg (sub_nonneg.mpr bp) (sub_nonneg.mpr sm.le)]
  have m := mul_le_mul_of_nonneg_right k
    (mul_nonneg (mul_nonneg ls.le (sub_nonneg.mpr sm.le)) c)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (sm.trans db))
  have t := mul_le_mul_of_nonneg_left first
    (sub_nonneg.mpr (sm.le.trans (db.le.trans bp)))
  linarith only [m,t]

theorem golden_identity {z : ℝ} (gold : z^2 + z = 1) (u : ℝ) :
    z^5*(1+u)-u^2*(1-u) = (u-z)^2*(u+2*z-1) := by
  have e := sub_eq_zero.mpr gold
  have iden : z^5*(1+u)-u^2*(1-u) - (u-z)^2*(u+2*z-1) =
      (z^2+z-1) * ((z^3-z^2)*(1+u)+2*u*z) := by ring
  exact sub_eq_zero.mp (by rw [iden,e,zero_mul])

theorem normalized {z u v : ℝ} (gold : z^2+z=1) (pos : 1/2 < z)
    (lo : 0 ≤ u) (hi : u < 1) (pv : 0 < v) :
    (1-v)*u^2*(v-u^2) ≤ z^5*v*(1-u^2) := by
  have nonneg := mul_nonneg (sq_nonneg (u-z))
    (show 0 ≤ u+2*z-1 by linarith)
  rw [← golden_identity gold u] at nonneg
  have one := mul_nonneg (mul_nonneg pv.le (sub_nonneg.mpr hi.le)) nonneg
  have two := mul_nonneg (sq_nonneg u) (sq_nonneg (v-u))
  linarith only [one,two]

theorem at_scale {z u v a C G p b : ℝ} (gold : z^2+z=1) (pos : 1/2 < z)
    (lo : 0 < u) (hi : u < 1) (uv : u^2 < v) (pp : 0 < p)
    (db : p*v < b) (bp : b ≤ p) (cp : 0 ≤ C)
    (large : G ≤ (p*v-p*u^2)*a) (small : b*G ≤ (p*u^2)*(b-p*v)*(C-a)) :
    G ≤ z^5*p*C := by
  have sm := mul_lt_mul_of_pos_left uv pp
  have h := height (mul_pos pp (pow_pos lo 2)) sm db bp cp large small
  have pv := (pow_pos lo 2).trans uv
  have n := normalized gold pos lo.le hi pv
  have bound := mul_le_mul_of_nonneg_right n (mul_nonneg (pow_pos pp 3).le cp)
  apply le_of_mul_le_mul_left _
    (mul_pos (mul_pos pp pv) (sub_pos.mpr (sm.trans (db.trans_le bp))))
  linarith only [h,bound]

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
