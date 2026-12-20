import IntervalCertificates.ClockRepair

/- The least weighted expansion, including rows that cannot be expanded. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r : ℝ}

def rate (s w : I → ℝ) (i j k : I) : ℝ :=
  (s k - s j)*w i + (s k - s i)*w j + (s j - s i)*w k

def line (A : Finset I) (a b s w : I → ℝ) (L U : ℝ) (d t : ℝ) : Prop :=
  (d = 0 ∧ t = 1) ∨
  (∃ i ∈ A, ∃ j ∈ A, d = gap a b s L U i j ∧ t = w i+w j) ∨
  ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, s i < s j ∧ s j < s k ∧
    (d = upper a b s i j k ∨ d = lower a b s i j k) ∧ t = rate s w i j k

def restored (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) : Prop :=
  0 ≤ r ∧ feasible A (fun i => a i-w i*r) (fun i => b i+w i*r) s L U

theorem weighted (lu : L ≤ U) :
    restored A a b s w L U r ↔ ∀ d t, line A a b s w L U d t → d ≤ t*r := by
  unfold restored
  rw [eliminate lu]
  constructor
  · rintro ⟨hr,he,ht⟩ d t (⟨rfl,rfl⟩|⟨i,hi,j,hj,rfl,rfl⟩|⟨i,hi,j,hj,k,hk,h1,h2,hd,rfl⟩)
    · simpa only [one_mul] using hr
    · specialize he i hi j hj
      unfold gap at he ⊢
      linarith only [he]
    · obtain ⟨x,y⟩ := ht i hi j hj k hk h1 h2
      rcases hd with rfl|rfl
      · unfold upper at x ⊢
        unfold rate
        linarith only [x]
      · unfold lower at y ⊢
        unfold rate
        linarith only [y]
  intro h
  refine ⟨?_,?_,?_⟩
  · simpa only [one_mul] using h 0 1 (Or.inl ⟨rfl,rfl⟩)
  · intro i hi j hj
    have e := h _ _ (Or.inr (Or.inl ⟨i,hi,j,hj,rfl,rfl⟩))
    unfold gap at e ⊢
    linarith only [e]
  intro i hi j hj k hk h1 h2
  have x := h _ _ (Or.inr (Or.inr ⟨i,hi,j,hj,k,hk,h1,h2,Or.inl rfl,rfl⟩))
  have y := h _ _ (Or.inr (Or.inr ⟨i,hi,j,hj,k,hk,h1,h2,Or.inr rfl,rfl⟩))
  unfold upper rate at x
  unfold lower rate at y
  unfold upper lower
  constructor
  · linarith only [x]
  · linarith only [y]

theorem positiveRates (hw : ∀ i ∈ A, 0 ≤ w i) {d t : ℝ}
    (h : line A a b s w L U d t) : 0 ≤ t := by
  rcases h with ⟨_,rfl⟩|⟨i,hi,j,hj,_,rfl⟩|⟨i,hi,j,hj,k,hk,h1,h2,_,rfl⟩
  · exact zero_le_one
  · exact add_nonneg (hw i hi) (hw j hj)
  · exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h2.le) (hw i hi))
      (mul_nonneg (sub_nonneg.mpr (h1.trans h2).le) (hw j hj)))
      (mul_nonneg (sub_nonneg.mpr h1.le) (hw k hk))

/-- A finite cover. Invalid slope orderings and zero rates are filtered later. -/
def candidates (A : Finset I) (a b s w : I → ℝ) (L U : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact insert (0,1) <| A.biUnion fun i => A.biUnion fun j =>
    insert (gap a b s L U i j,w i+w j) <| A.biUnion fun k =>
      {(upper a b s i j k,rate s w i j k),(lower a b s i j k,rate s w i j k)}

theorem covers {d t : ℝ} (h : line A a b s w L U d t) :
    (d,t) ∈ candidates A a b s w L U := by
  classical
  unfold candidates
  rcases h with ⟨rfl,rfl⟩|⟨i,hi,j,hj,rfl,rfl⟩|⟨i,hi,j,hj,k,hk,_,_,hd,rfl⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_insert_self _ _⟩⟩)
  · apply mem_insert_of_mem
    refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_insert_of_mem ?_⟩⟩
    refine mem_biUnion.mpr ⟨k,hk,?_⟩
    rcases hd with rfl|rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)

/-- Either a permanent obstruction, or one attaining comparison valid for every radius. -/
theorem radius (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i) :
    (∃ d : ℝ, line A a b s w L U d 0 ∧ 0 < d ∧ ∀ r, ¬ restored A a b s w L U r) ∨
    ∃ d t : ℝ, line A a b s w L U d t ∧ 0 < t ∧ 0 ≤ d ∧
      ∀ r, restored A a b s w L U r ↔ d/t ≤ r := by
  classical
  by_cases bad : ∃ d : ℝ, line A a b s w L U d 0 ∧ 0 < d
  · obtain ⟨d,h,hd⟩ := bad
    refine Or.inl ⟨d,h,hd,fun r e => ?_⟩
    have no := (weighted lu).mp e d 0 h
    exact hd.not_ge (by simpa only [zero_mul] using no)
  right
  let T := (candidates A a b s w L U).filter fun p => line A a b s w L U p.1 p.2 ∧ 0 < p.2
  have orig : line A a b s w L U 0 1 := Or.inl ⟨rfl,rfl⟩
  have start : (0,1) ∈ T := mem_filter.mpr ⟨covers orig,orig,zero_lt_one⟩
  obtain ⟨⟨d,t⟩,mem,top⟩ := exists_max_image T (fun p => p.1/p.2) ⟨_,start⟩
  have ch : line A a b s w L U d t ∧ 0 < t := (mem_filter.mp mem).2
  have h0 : (0:ℝ)/1 ≤ d/t := top _ start
  refine ⟨d,t,ch.1,ch.2,?_,fun r => ?_⟩
  · have hr : 0 ≤ d/t := by simpa using h0
    simpa using (le_div_iff₀ ch.2).mp hr
  rw [weighted lu]
  constructor
  · intro h
    exact (div_le_iff₀ ch.2).mpr (by rw [mul_comm]; exact h d t ch.1)
  intro bound e v pair
  rcases (positiveRates hw pair).eq_or_lt with eq | lt
  · subst v
    rw [zero_mul]
    exact le_of_not_gt (fun gt => bad ⟨e,pair,gt⟩)
  have up : e/v ≤ d/t := top (e,v) (mem_filter.mpr ⟨covers pair,pair,lt⟩)
  rw [mul_comm]
  exact (div_le_iff₀ lt).mp (up.trans bound)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
