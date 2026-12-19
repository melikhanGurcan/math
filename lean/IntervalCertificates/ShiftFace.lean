import IntervalCertificates.BoxDual

/-! Locating every optimal normalized multiplier for a positive displacement.
The same feasible point serves for the whole optimal face. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

variable {r d a b l h : ℝ} {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

private theorem strictOutside {z w : ℝ} (lo : 7/60 ≤ r) (hi : r ≤ 7/6)
    (hd : 0 < d) (lim : d ≤ center r 0 + 10) (hz : 0 ≤ z) (cap : z ≤ 2*r)
    (regime : (d ≤ 3*r ∧ w = d/3 ∧ z = 0) ∨
      (9*z ≤ 2*(d-3*r) ∧ w = (3*d-3*z-2*r)/7))
    (i : Fin 26) (e₀ : i ≠ 0) (e₆ : i ≠ 6) (e₁₇ : i ≠ 17)
    (e₁₈ : i ≠ 18) (e₂₃ : i ≠ 23) (e₂₄ : i ≠ 24) :
    0 < rowGap (10*r-5) (r+w) (displaced r d w z) i := by
  norm_num [center] at lim
  fin_cases i <;> (try contradiction) <;> clear e₀ e₆ e₁₇ e₁₈ e₂₃ e₂₄ <;>
    norm_num [rowGap,sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,
      sharedB,displaced,center] <;> (try simp +decide) <;>
    rcases regime with ⟨cut,m,n⟩|⟨cut,m⟩ <;> linarith

private theorem jointSlack (r d l w z : ℝ) :
    rowGap (10*r-5) (r+w) (displaced r d w z) 17 +
      3 * (displaced r d w z 5 - leftEdge r d a l 5) = 6*r + 3*l := by
  rw [show (17 : Fin 26) = ⟨17, by decide⟩ from rfl]
  norm_num [rowGap,sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,
    sharedB,displaced,leftEdge,center]
  try simp +decide
  ring

private theorem offsetRegime (lo : 7/60 ≤ r) (hh : 0 ≤ h) :
    (d ≤ 3*r ∧ excess r d h = d/3 ∧ offset r d h = 0) ∨
    (9*offset r d h ≤ 2*(d-3*r) ∧ excess r d h = (3*d-3*offset r d h-2*r)/7) := by
  rcases le_total d (3*r) with near|far
  · left
    refine ⟨near,max_eq_left (max_le (by linarith) (by linarith)),?_⟩
    rw [offset,max_eq_left (by linarith : 2*(d-3*r)/9 ≤ 0)]
    exact min_eq_right (le_min hh (by linarith))
  right
  rw [offset, max_eq_right (by linarith : (0:ℝ) ≤ 2*(d-3*r)/9)]
  have U := min_le_right (min h (2*r)) (2*(d-3*r)/9)
  have V := min_le_left (min h (2*r)) (2*(d-3*r)/9)
  have M := V.trans (min_le_left _ _)
  have N := V.trans (min_le_right _ _)
  refine ⟨by linarith only [U],le_antisymm ?_ ?_⟩
  · exact max_le (by linarith only [U]) (max_le (by linarith only [M]) (by linarith only [N]))
  · let y := max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7)
    change _ ≤ max (d/3) y
    rcases le_total (min h (2*r)) (2*(d-3*r)/9) with m|m
    · rw [min_eq_left m]
      apply le_trans _ (le_max_right _ _)
      rcases le_total h (2*r) with v|v
      · rw [min_eq_left v]
        exact le_max_left _ _
      · rw [min_eq_right v, show (3*d-3*(2*r)-2*r)/7 = (3*d-8*r)/7 by ring]
        exact le_max_right _ _
    · rw [min_eq_right m]
      exact le_trans (by linarith : _ ≤ d/3) (le_max_left _ _)

private theorem closedSideTerm {w v : Fin 6 → ℝ} (hw : side w)
    (hv : ∀ j, held j → 0 ≤ v j) (j : Fin 6) : 0 ≤ w j * v j := by
  by_cases hj : held j
  · exact mul_nonneg (hw.1 j) (hv j hj)
  · rw [hw.2 j hj, zero_mul]

/-- Equality forces complementary slackness simultaneously for model rows
    and for both collections of bound rows. -/
theorem matchingTerms {t s : ℝ} {L H x : Fin 6 → ℝ}
    (hf : admissible t s L H x) (hn : normalized u p q) (eq : score t L H u p q = s) :
    (∀ i, u i * rowGap t s x i = 0) ∧
    (∀ j, p j * (H j - x j) = 0) ∧ (∀ j, q j * (x j - L j) = 0) := by
  have A (i : Fin 26) : 0 ≤ u i * rowGap t s x i :=
    mul_nonneg (hn.1 i) (sub_nonneg.mpr (hf.1.2 i))
  have B := closedSideTerm (v := fun j => H j - x j) hn.2.1
    (fun j hj => sub_nonneg.mpr (hf.2 j hj).2)
  have C := closedSideTerm (v := fun j => x j - L j) hn.2.2.1
    (fun j hj => sub_nonneg.mpr (hf.2 j hj).1)
  have e := gapIdentity t s L H x hn
  rw [eq] at e
  have f : 0 ≤ dot u (rowGap t s x) := Finset.sum_nonneg (fun i _ => A i)
  have g : 0 ≤ dot p (fun j => H j - x j) := Finset.sum_nonneg (fun j _ => B j)
  have k : 0 ≤ dot q (fun j => x j - L j) := Finset.sum_nonneg (fun j _ => C j)
  have fu : dot u (rowGap t s x) = 0 := by linarith only [e,f,g,k]
  have fp : dot p (fun j => H j - x j) = 0 := by linarith only [e,f,g,k]
  have fq : dot q (fun j => x j - L j) = 0 := by linarith only [e,f,g,k]
  exact ⟨fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => A j)).mp fu i (Finset.mem_univ i),
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => B j)).mp fp i (Finset.mem_univ i),
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => C j)).mp fq i (Finset.mem_univ i)⟩

/-- Throughout the feasible region with positive displacement, only six
    model rows can carry weight. Row 17 and the lower bound on coordinate 5
    cannot simultaneously carry weight. This includes all regime ties. -/
theorem shiftedFace (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10)
    (hn : normalized u p q) (hs : displacedScore r d a b l h u p q = r + excess r d h) :
    (∀ i : Fin 26, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0) ∧
    (u 17 = 0 ∨ q 5 = 0) := by
  have w := displacedWitness lo hi hd.le ha hb hl hh lim
  obtain ⟨A,_,C⟩ := matchingTerms w hn hs
  have hz : 0 ≤ offset r d h := le_min (le_min hh (by linarith)) (le_max_left _ _)
  have cap : offset r d h ≤ 2*r := le_trans (min_le_left _ _) (min_le_right _ _)
  constructor
  · intro i h0 h6 h17 h18 h23 h24
    exact (mul_eq_zero.mp (A i)).resolve_right
      (strictOutside lo hi hd lim hz cap (offsetRegime lo hh) i h0 h6 h17 h18 h23 h24).ne'
  · rcases mul_eq_zero.mp (A 17) with m|m
    · exact Or.inl m
    rcases mul_eq_zero.mp (C 5) with n|n
    · exact Or.inr n
    have f := jointSlack (a := a) r d l (excess r d h) (offset r d h)
    rw [m,n] at f
    linarith only [f,lo,hl]

end
end IntervalCertificates.Axis.DelayBox
