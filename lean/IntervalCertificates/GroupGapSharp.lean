import IntervalCertificates.GroupGapCost

/- Each nonempty run bound is attained simultaneously. For each
   floor j between the endpoint sizes, the best scalar value is j+1. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {m j : ℕ}

theorem line (pos : 0 < m) (j : ℕ) (L : Edges) (h : L ∈ menu m) :
    (j : ℝ) + 1 ≤ reduced card (cost m) 1 L + 1*j := by
  have ok := mem_options.mp h
  obtain ⟨_,_,a,b,_⟩ := sizes pos
  unfold reduced
  rcases choice pos ok with g | rfl
  · have le := card_le_card g
    rw [a] at le
    have q := (Nat.cast_le (α:=ℝ)).mpr le
    rw [augmented pos g ok.2.1]
    push_cast at q
    linarith
  rw [b,(costs pos).2]
  push_cast
  linarith

theorem every_price (pos : 0 < m) (low : m+2 ≤ j) (high : j ≤ 2*m+3) (a : ℝ) :
    ∃ Y ∈ menu m, reduced card (cost m) a Y + a*j ≤ (j : ℝ) + 1 := by
  obtain ⟨_,_,x,y,_⟩ := sizes pos
  obtain ⟨u,v⟩ := costs pos
  rcases le_total a 1 with small | big
  · refine ⟨left m,mem_options.mpr (left_ok m),?_⟩
    have le := (Nat.cast_le (α:=ℝ)).mpr low
    unfold reduced
    rw [x,u]
    push_cast at le ⊢
    linarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr le)]
  refine ⟨right m,mem_options.mpr (right_ok m),?_⟩
  have le := (Nat.cast_le (α:=ℝ)).mpr high
  unfold reduced
  rw [y,v]
  push_cast at le ⊢
  linarith [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr le)]

theorem gap_run (pos : 0 < m) :
    Run (fixed m) (whole m) (m+1) (2*m+3) (charge m) (m+3) m := by
  intro j lo hi
  have l : m+2 ≤ j := by omega
  have h : j ≤ 2*m+3 := by omega
  obtain ⟨⟨L,mem,sz,_⟩,least⟩ := exact_minimum pos l h
  have lt : (j : ℝ) + 1 < min (2*(j : ℝ) - m - 1) (2*m+4) := by
    have u := (Nat.cast_le (α:=ℝ)).mpr lo
    have v := (Nat.cast_lt (α:=ℝ)).mpr hi
    push_cast at u v
    exact lt_min (by linarith) (by linarith)
  refine ⟨⟨L,mem,sz⟩,fun a _ => ?_⟩
  obtain ⟨Y,hY,better⟩ := every_price pos l h a
  exact ⟨Y,hY,fun Z hz q => lt_of_le_of_lt better (lt_of_lt_of_le lt (least Z hz q))⟩

theorem attained (pos : 0 < m) :
    ∃ (V : Finset ℕ) (E H : Edges) (r t : ℕ) (w : Finset ℕ → ℝ),
      Simple V H ∧ E ⊆ H ∧ t - 2*r = 1 ∧ r = rank H ∧
      r + (t-2*r) = m+2 ∧ r = m+1 ∧ V.card = 2*m+3 ∧ H.card = 2*m+4 ∧
      (∀ e ∈ E, w e = 0) ∧ (∀ e ∈ H, 0 ≤ w e) ∧ Run E H r t w (m+3) m := by
  refine ⟨vertices m,fixed m,whole m,m+1,2*m+3,charge m,simple pos,
    (left_ok m).1.trans (left_ok m).2.1,by omega,(exact_rank pos).symm,by omega,rfl,
    card_range _,(sizes pos).2.2.2.2,fixed_cost m,?_,gap_run pos⟩
  intro e _
  unfold charge
  split
  · exact add_nonneg (Nat.cast_nonneg _) (by norm_num)
  split <;> norm_num

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
