import IntervalCertificates.SharedCenterRows

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared
open Finset
noncomputable section

variable {Y I J P : Type} [DecidableEq Y] [DecidableEq J] [DecidableEq I]

/-- From separate cover witnesses to one common set, for any incidence
    relation. Each row lists the indices it can hit and its candidate
    centres with repetitions allowed. The output exhibits pooled hits. -/
theorem poolWitnesses (a : Finset Y) (b : Finset J) (s : Y → Finset I)
    (test : Y → I → P → Prop) (centres : Y × J → P)
    (indiv : ∀ y ∈ a, ∀ i ∈ s y, ∃ j ∈ b, test y i (centres (y,j)))
    (k : ℕ) {p : Y} (hp : p ∈ a) (big : b.card*k ≤ (s p).card) :
    ∃ (C : Finset P) (u : Finset (Y × I)), C.card ≤ b.card ∧
      (∀ z ∈ u, z.1 ∈ a ∧ z.2 ∈ s z.1 ∧ ∃ c ∈ C, test z.1 z.2 c) ∧
      b.card*k + min b.card (∑ y ∈ a, ((s y).card - b.card*k)) ≤ u.card := by
  classical
  by_cases empty : b = ∅
  · exact ⟨∅,∅,by simp [empty]⟩
  obtain ⟨j0,_⟩ := nonempty_iff_ne_empty.mpr empty
  let rows := a.biUnion fun i => (s i).image (Prod.mk i)
  have parts {z : Y × I} : z ∈ rows ↔ z.1 ∈ a ∧ z.2 ∈ s z.1 := by
    rcases z with ⟨y,i⟩
    simp [rows]
  have lift (z : Y × I) :
      ∃ j, z ∈ rows → j ∈ b ∧ test z.1 z.2 (centres (z.1,j)) := by
    by_cases hz : z ∈ rows
    · obtain ⟨j,hj,e⟩ := indiv _ (parts.mp hz).1 _ (parts.mp hz).2
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    exact ⟨j0,fun h => (hz h).elim⟩
  choose f hf using lift
  let g (z : Y × I) := (z.1,f z)
  let w (e : Y × J) := (rows.filter fun z => g z = e).card
  have row (y : Y) (hy : y ∈ a) : total b w y = (s y).card := by
    have occ : rows.filter (fun z => g z ∈ ({y} ×ˢ b : Finset (Y × J))) =
        (s y).image (Prod.mk y) := by
      ext ⟨i,x⟩
      constructor
      · intro hz
        obtain ⟨u,v⟩ := mem_filter.mp hz
        have he : i = y := mem_singleton.mp (mem_product.mp v).1
        subst i
        exact mem_image.mpr ⟨x,(parts.mp u).2,rfl⟩
      intro hz
      obtain ⟨j,hj,eq⟩ := mem_image.mp hz
      obtain ⟨e,h⟩ := Prod.mk.inj eq
      subst i
      subst x
      have u : (y,j) ∈ rows := parts.mpr ⟨hy,hj⟩
      exact mem_filter.mpr ⟨u,mem_product.mpr ⟨mem_singleton_self _,(hf _ u).1⟩⟩
    have h := sum_card_fiberwise_eq_card_filter rows ({y} ×ˢ b) g
    rw [occ,card_image_of_injective _ (show Function.Injective
      (Prod.mk y : I → Y × I) by intro i j; simp),sum_product,sum_singleton] at h
    exact h
  obtain ⟨t,_,n,ge⟩ := selectRows a b w hp k (by rwa [row _ hp])
  refine ⟨t.image centres,rows.filter (fun z => g z ∈ t),card_image_le.trans n.le,?_,?_⟩
  · intro z hz
    obtain ⟨u,v⟩ := mem_filter.mp hz
    obtain ⟨e,h⟩ := parts.mp u
    exact ⟨e,h,centres (g z),mem_image_of_mem _ v,(hf z u).2⟩
  have eq : excess a b w k = ∑ y ∈ a, ((s y).card - b.card*k) :=
    sum_congr rfl fun y hy => by rw [row _ hy]
  rw [← eq,← sum_card_fiberwise_eq_card_filter]
  exact ge

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared
