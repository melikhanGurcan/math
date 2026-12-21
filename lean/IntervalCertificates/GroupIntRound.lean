import IntervalCertificates.GroupIntPrice

/- Rounding certificates, price selection and the integer allocation
   used by the cycle at a prescribed position. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.RoundPrice
open Finset
noncomputable section
open scoped Classical

/-- The integer ceiling conditions for the dual are exactly the
    floor conditions for the residual after rounding. -/
theorem rounded (P h : ℤ) (D : ℝ) :
    ((h : ℝ)-1 < D ∧ D ≤ h) ↔
      (((P-h : ℤ) : ℝ) ≤ P-D ∧ P-D < ((P-h : ℤ) : ℝ)+1) := by
  rw [Int.cast_sub]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]

/-- M and M+1 bracket the crossing. -/
theorem neighbors {A B C : ℝ} {M : ℤ} (ap : 0 < A) (bp : 0 < B)
    (before : (A+B)*M ≤ B*C) (after : B*C ≤ (A+B)*((M : ℝ)+1))
    (V : ℤ) :
    min (A*V) (B*(C-V)) ≤ max (min (A*M) (B*(C-M)))
      (min (A*((M : ℝ)+1)) (B*(C-((M : ℝ)+1)))) := by
  rcases le_or_gt V M with lo | hi
  · apply le_max_of_le_left
    rw [min_eq_left (show A*M ≤ B*(C-M) by linarith only [before])]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr lo) ap.le)
  apply le_max_of_le_right
  have high : (M : ℝ)+1 ≤ V := by exact_mod_cast (show M+1 ≤ V by omega)
  rw [min_eq_right (show B*(C-((M : ℝ)+1)) ≤ A*((M : ℝ)+1) by linarith only [after])]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left high C) bp.le)

/-- Every integer total in the permitted interval can be distributed
    across the remaining edges. -/
theorem distribute {u C : ℤ} (uc : u ≤ C) (n : ℕ) {T : ℤ}
    (lo : (n : ℤ)*u ≤ T) (hi : T ≤ (n : ℤ)*C) :
    ∃ w : ℕ → ℤ, (∀ e ∈ range n, u ≤ w e ∧ w e ≤ C) ∧ ∑ e ∈ range n, w e = T := by
  induction n generalizing T with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at lo hi
    exact ⟨fun _ => u,by simp,by simpa using le_antisymm lo hi⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at lo hi
    let v := max u (T-(n : ℤ)*C)
    have bound : u ≤ v ∧ v ≤ C := ⟨le_max_left _ _,max_le uc (by omega)⟩
    have room := mul_le_mul_of_nonneg_left uc (Int.natCast_nonneg n)
    obtain ⟨w,hw,eq⟩ := ih (T:=T-v) (by unfold v; omega) (by unfold v; omega)
    refine ⟨fun e => if e = n then v else w e,?_,?_⟩
    · intro e he
      rw [mem_range] at he
      by_cases same : e = n
      · simpa only [if_pos same] using bound
      simp only [if_neg same]
      exact hw e (mem_range.mpr (by omega))
    rw [sum_range_succ,if_pos rfl]
    have replace : ∑ e ∈ range n, (if e = n then v else w e) = ∑ e ∈ range n, w e :=
      sum_congr rfl (fun e he => if_neg (ne_of_lt (mem_range.mp he)))
    rw [replace,eq,sub_add_cancel]

/-- For q = p-d, T is the tail cost. L is d times the tie price. -/
theorem cycle {q d i u C : ℤ} (qp : 0 < q) (ip : 0 < i) (id : i < d)
    (up : 0 < u) (uc : u < C) :
    let T := max ((q+d-i)*u) (q*C)
    let L := i*u+T-q*C
    (q+d-i)*u ≤ T ∧ T ≤ (q+d-i)*C ∧
      0 < L ∧ L < d*u ∧ i*u ≤ L ∧ d*u-L = min ((d-i)*u) (q*(C-u)) := by
  have pos := mul_pos ip up
  have room := mul_le_mul_of_nonneg_left uc.le (show 0 ≤ q+d-i by omega)
  have slack := mul_pos (sub_pos.mpr id) up
  have cap := mul_pos qp (sub_pos.mpr uc)
  have enough := mul_pos (sub_pos.mpr id) (up.trans uc)
  dsimp only
  rcases le_total ((q+d-i)*u) (q*C) with lo | hi
  · rw [max_eq_right lo,min_eq_left (show (d-i)*u ≤ q*(C-u) by linarith only [lo])]
    exact ⟨lo,by linarith only [enough],by linarith only [pos],
      by linarith only [slack],by linarith,by ring⟩
  rw [max_eq_left hi,min_eq_right (show q*(C-u) ≤ (d-i)*u by linarith only [hi])]
  exact ⟨le_rfl,room,by linarith only [pos,hi],by linarith only [cap],
    by linarith only [hi],by ring⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.RoundPrice
