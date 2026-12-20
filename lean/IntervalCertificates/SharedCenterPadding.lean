import IntervalCertificates.SharedCenterInterpolation

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
open Finset
noncomputable section

variable {Y J : Type} [DecidableEq Y] [DecidableEq J]
    {a : Finset Y} {b : Finset J} {v : Cell Y J → ℕ} {r : Finset (Cell Y J)}
    {p : Y} {T : Finset (Loc Y J)} {d : ℕ}

theorem inDomain {z : Cell Y J} (hz : z ∈ a ×ˢ b) :
    site r z ∈ domain a b := by
  obtain ⟨hy,hj⟩ := mem_product.mp hz
  refine mem_product.mpr ⟨?_,hj⟩
  by_cases u : z ∈ r
  · simp [site,u]
  simp [site,u,hy]

theorem fillSlots (sub : T ⊆ domain a b) (space : T.card + d ≤ b.card)
    (room : 0 < d → ∃ p ∈ a, ∀ j ∈ b, 0 < v (p,j)) :
    score (a ×ˢ b) r v T + d ≤ best a b r v := by
  induction d generalizing T with
  | zero =>
    exact le_sup (f := score (a ×ˢ b) r v)
      (show T ∈ choices a b from mem_filter.mpr ⟨mem_powerset.mpr sub,space⟩)
  | succ d ih =>
    obtain ⟨p,hp,full⟩ := room (Nat.succ_pos _)
    obtain ⟨j,hj,hole⟩ : ∃ j ∈ b, site r (p,j) ∉ T := by
      by_contra no
      have incl : b.image (fun j => site r (p,j)) ⊆ T := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact of_not_not fun h => no ⟨j,hj,h⟩
      have inj : Set.InjOn (fun j => site r (p,j)) b :=
        fun _ _ _ _ h => congrArg Prod.snd h
      have := (card_image_of_injOn inj).symm.le.trans (card_le_card incl)
      omega
    have z : (p,j) ∈ a ×ˢ b := mem_product.mpr ⟨hp,hj⟩
    let U := insert (site r (p,j)) T
    have cap : U.card + d ≤ b.card := by
      rw [show U.card = T.card+1 from card_insert_of_notMem hole]
      omega
    have hs : U ⊆ domain a b := insert_subset_iff.mpr ⟨inDomain z,sub⟩
    have gain : insert (p,j) (visible (a ×ˢ b) r T) ⊆ visible (a ×ˢ b) r U := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x
        exact mem_filter.mpr ⟨z,mem_insert_self ..⟩
      obtain ⟨m,t⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,mem_insert_of_mem t⟩
    have h := sum_le_sum_of_subset (f := v) gain
    rw [sum_insert (show (p,j) ∉ visible (a ×ˢ b) r T from
      fun hx => hole (mem_filter.mp hx).2)] at h
    apply le_trans _ (ih hs cap (fun _ => ⟨p,hp,full⟩))
    unfold score
    have f := Nat.add_le_add_right (full j hj) (score (a ×ˢ b) r v T)
    rw [Nat.add_comm d 1,← Nat.add_assoc,Nat.add_comm _ 1]
    exact Nat.add_le_add_right (f.trans h) d

theorem attainsBest (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J))
    (v : Cell Y J → ℕ) :
    ∃ T ⊆ domain a b, T.card ≤ b.card ∧ score (a ×ˢ b) r v T = best a b r v := by
  have ex : (choices a b).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨T,hT,e⟩ := exists_mem_eq_sup (s := choices a b) ex (score (a ×ˢ b) r v)
  obtain ⟨sub,cap⟩ := mem_filter.mp hT
  exact ⟨T,mem_powerset.mp sub,cap,e.symm⟩

theorem oneRow (p : Y) (b : Finset J) (r : Finset (Cell Y J)) (v : Cell Y J → ℕ) :
    best {p} b r v = total b v p := by
  have all : (∑ z ∈ ({p} ×ˢ b : Finset (Cell Y J)), v z) = total b v p := by
    simp [total]
  apply le_antisymm
  · apply Finset.sup_le
    intro T _
    exact (sum_le_sum_of_subset (f := v) (filter_subset ..)).trans all.le
  let T := b.image fun j => site r (p,j)
  have h : T ∈ choices {p} b := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,card_image_le⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact inDomain (mem_product.mpr ⟨mem_singleton_self _,hj⟩)
  have e : visible ({p} ×ˢ b) r T = {p} ×ˢ b := by
    apply filter_true_of_mem
    rintro ⟨y,j⟩ hm
    obtain ⟨u,v⟩ := mem_product.mp hm
    obtain rfl := mem_singleton.mp u
    exact mem_image_of_mem _ v
  apply le_trans _ (le_sup (f := score ({p} ×ˢ b) r v) h)
  rw [score,e,all]

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
