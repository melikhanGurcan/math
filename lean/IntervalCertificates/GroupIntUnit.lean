import IntervalCertificates.GroupGapEnvelope

/- A single positive charge gives an exact supporting price
   on every feasible floor of any finite upward closed family. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.UnitPrice
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {H : Finset α} {F : Finset (Finset α)}
  {w : α → ℝ} {K : ℝ} {j : ℕ}

/-- A feasible choice with a lower certificate using just price zero or K. -/
theorem support (inside : ∀ L ∈ F, L ⊆ H)
    (up : ∀ L ∈ F, ∀ M, L ⊆ M → M ⊆ H → M ∈ F)
    (pos : 0 < K) (only : ∀ e ∈ H, w e ≤ 0 ∨ w e = K)
    (feas : ∃ L ∈ F, j ≤ L.card) :
    ∃ X ∈ F, j ≤ X.card ∧ ∃ a : ℝ, (a = 0 ∨ a = K) ∧
      ∀ L ∈ F, (∑ e ∈ X, w e) ≤ (∑ e ∈ L, w e) - a*L.card + a*j := by
  obtain ⟨Y,y,room⟩ := feas
  let c := fun L : Finset α => ∑ e ∈ L, w e
  obtain ⟨T,t,cheap⟩ := exists_min_image F c ⟨Y,y⟩
  obtain ⟨X,h,maximal⟩ := exists_max_image (F.filter fun L => c L ≤ c T) card
    ⟨T,mem_filter.mpr ⟨t,le_rfl⟩⟩
  obtain ⟨x,cx⟩ := mem_filter.mp h
  rcases le_or_gt j X.card with enough | short
  · refine ⟨X,x,enough,0,Or.inl rfl,fun L l => ?_⟩
    simpa only [zero_mul,sub_zero,add_zero] using cx.trans (cheap L l)
  obtain ⟨Z,xz,zh,size⟩ := exists_subsuperset_card_eq (inside X x) short.le
    (room.trans (card_le_card (inside Y y)))
  have full : ∀ e ∈ H \ Z, w e = K := by
    intro e he
    obtain ⟨yes,no⟩ := mem_sdiff.mp he
    have miss : e ∉ X := fun m => no (xz m)
    rcases only e yes with low | eq
    · have better : c (insert e X) ≤ c T := by
        unfold c at cx ⊢
        rw [sum_insert miss]
        linarith only [low,cx]
      have big := maximal (insert e X) (mem_filter.mpr
        ⟨up X x _ (subset_insert e X) (insert_subset yes (inside X x)),better⟩)
      rw [card_insert_of_notMem miss] at big
      omega
    exact eq
  refine ⟨Z,up X x Z xz zh,size.ge,K,Or.inr rfl,fun L l => ?_⟩
  have lh := inside L l
  have bound := sum_le_card_nsmul (H \ L) w K (fun e he =>
    (only e (mem_sdiff.mp he).1).elim (fun r => r.trans pos.le) Eq.le)
  rw [nsmul_eq_mul] at bound
  have tail := sum_sdiff (f:=w) zh
  rw [sum_congr rfl full,sum_const,nsmul_eq_mul] at tail
  have zc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card zh)
  have lc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card lh)
  rw [size] at zc
  push_cast at zc lc
  linarith only [tail,bound,sum_sdiff (f:=w) lh,congrArg (fun n => n*K) zc,
    congrArg (fun n => n*K) lc]

theorem unitCap (inside : ∀ L ∈ F, L ⊆ H)
    (up : ∀ L ∈ F, ∀ M, L ⊆ M → M ⊆ H → M ∈ F)
    (cap : ∀ e ∈ H, ∃ v : ℤ, v ≤ 1 ∧ w e = (v : ℝ)) :
    ¬ StrictFloor F card (fun L => ∑ e ∈ L, w e) j := by
  intro gap
  have only : ∀ e ∈ H, w e ≤ 0 ∨ w e = 1 := by
    intro e he
    obtain ⟨v,h,eq⟩ := cap e he
    rw [eq]
    rcases le_or_gt v 0 with low | high
    · exact Or.inl (by exact_mod_cast low)
    exact Or.inr (by exact_mod_cast (show v = 1 by omega))
  obtain ⟨X,x,size,a,choice,cert⟩ := support inside up zero_lt_one only gap.1
  have nn : 0 ≤ a := by rcases choice with rfl | rfl <;> simp
  obtain ⟨Y,y,cut⟩ := gap.2 a nn
  exact (not_lt_of_ge (cert Y y)) (cut X x size)

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.UnitPrice
