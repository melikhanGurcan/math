import IntervalCertificates.GroupIntPrice

/- Simultaneous attainment for a fixed price list. The graph bounds
   supply the two support inequalities and the order of the split costs. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Joint
noncomputable section

variable {d i k s q C a u v G h : ℝ}

/-- At equality the split cost and common multiplier fix the height. -/
theorem tight (ip : 0 < i) (id : i < d)
    (small : G ≤ i*(u-a)) (large : G+(d-i)*(u-a) ≤ h)
    (eq : d*G = i*h) :
    d*(u-a) = h := by
  have dp := ip.trans id
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr id)
    linarith only [mul_le_mul_of_nonneg_left large dp.le,eq]
  apply le_of_mul_le_mul_left _ ip
  linarith only [mul_le_mul_of_nonneg_left small dp.le,eq]

/-- Two sharp positions force a common split cost. The earlier
    position only needs comparison against its preceding price. -/
theorem necessary (ip : 0 < i) (ik : i < k) (kd : k < d)
    (qp : 0 < q) (up : 0 < u) (uv : u ≤ v)
    (left : d*(u-a) = min ((d-i)*u) (q*(C-u)))
    (right : d*(v-a) = min ((d-k)*v) (q*(C-v)))
    (prev : min ((d-i)*(u-1)) (q*(C-(u-1))) ≤ min ((d-i)*u) (q*(C-u))) :
    u = v ∧ (d-i)*(u-1) ≤ q*(C-u) ∧ q*(C-u) ≤ (d-k)*u := by
  have dp := (ip.trans ik).trans kd
  have ru := right.le.trans (min_le_left _ _)
  have rv := right.le.trans (min_le_right _ _)
  have strict : d*(u-a) < (d-i)*u := by
    linarith only [ru,mul_lt_mul_of_pos_right ik up,mul_le_mul_of_nonneg_left uv (ip.trans ik).le]
  have eq : d*(u-a) = q*(C-u) := by
    rcases min_choice ((d-i)*u) (q*(C-u)) with lo | hi
    · exact (ne_of_lt strict (left.trans lo)).elim
    exact left.trans hi
  have same : u = v := by
    by_contra ne
    linarith only [rv,eq,mul_pos (add_pos dp qp) (sub_pos.mpr (lt_of_le_of_ne uv ne))]
  subst v
  refine ⟨rfl,?_,by linarith only [eq,ru]⟩
  rcases min_le_iff.mp (prev.trans (min_le_right _ _)) with first | second
  · exact first
  linarith only [second,qp]

/-- Every intermediate position has the same maximizing split price.
    The constant-price cycle realizes this height when its tie price
    satisfies the last hypothesis. -/
theorem sufficient {U : ℤ} (is : i ≤ s) (sk : s ≤ k) (kd : k < d)
    (qp : 0 < q) (up : (1 : ℝ) ≤ U)
    (lo : (d-i)*((U : ℝ)-1) ≤ q*(C-U))
    (hi : q*(C-U) ≤ (d-k)*U)
    (tie : d*a = d*U-q*(C-U)) :
    d*((U : ℝ)-a) = min ((d-s)*U) (q*(C-U)) ∧
    ∀ V : ℤ, min ((d-s)*V) (q*(C-V)) ≤ d*((U : ℝ)-a) := by
  have eq : d*((U : ℝ)-a) = q*(C-U) := by linarith only [tie]
  rw [eq]
  refine ⟨(min_eq_right (hi.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left sk d) (zero_le_one.trans up)))).symm,fun V => ?_⟩
  rcases lt_or_ge V U with lt | ge
  · have step : (V : ℝ) ≤ (U : ℝ)-1 := by
      exact_mod_cast (show V ≤ U-1 by omega)
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left step
      (sub_nonneg.mpr (sk.trans kd.le))).trans ((mul_le_mul_of_nonneg_right
        (sub_le_sub_left is d) (sub_nonneg.mpr up)).trans lo))
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Int.cast_le.mpr ge) C) qp.le)

/-- Classification for a run of at least two interior positions. -/
theorem wholeRun {D Q M : ℤ} (size : 3 ≤ D) (core : 0 < Q) (cap : 2 ≤ M) :
    (∃ U : ℤ, 1 ≤ U ∧ U < M ∧ (D-1)*(U-1) ≤ Q*(M-U) ∧ Q*(M-U) ≤ U) ↔
      (Q = 1 ∧ M = 2) ∨ (D = 3 ∧ ((Q = 1 ∧ M = 4) ∨ (Q = 2 ∧ M = 3))) := by
  constructor
  · rintro ⟨U,up,um,lo,hi⟩
    have b := mul_le_mul_of_nonneg_right (show 2 ≤ D-1 by omega) (show 0 ≤ U-1 by omega)
    have q := mul_le_mul_of_nonneg_left (show 1 ≤ M-U by omega) core.le
    have small : U = 1 ∨ U = 2 := by omega
    rcases small with rfl | rfl
    · have h : Q = 1 := by omega
      subst Q
      simp only [one_mul] at hi
      omega
    · have h : Q = 1 ∨ Q = 2 := by omega
      rcases h with rfl | rfl <;> simp only [one_mul,show (2:ℤ)-1 = 1 by decide,mul_one] at lo hi <;> omega
  rintro (⟨rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
  · exact ⟨1,by simp⟩
  · exact ⟨2,by decide⟩
  exact ⟨2,by decide⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Joint
