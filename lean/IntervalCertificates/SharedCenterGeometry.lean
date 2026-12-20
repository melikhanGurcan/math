import IntervalCertificates.SharedCenterPadding

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
open Finset
noncomputable section

variable {Y J : Type} [DecidableEq Y] [DecidableEq J]
abbrev Label (Y J : Type) := Loc Y J ⊕ (Y × ℕ)

def extra (a : Finset Y) (D : Y → ℕ) :=
  a.biUnion (fun i => (range (D i)).image (Prod.mk i))

theorem extraRow (y : Y) (D : Y → ℕ) :
    (extra {y} D).card = D y := by
  simp [extra,card_image_of_injective _ (show Function.Injective (Prod.mk y : ℕ → Y × ℕ)
    by intro i j; simp)]

def apart (x : Label Y J → ℝ) (R : ℝ) :=
  ∀ i j c, |x i - c| ≤ R → |x j - c| ≤ R → i = j

def hit (C : Finset ℝ) (x : ℝ) (e : ℝ) := ∃ c ∈ C, |x - c| ≤ e

open scoped Classical in
def actual (x : Label Y J → ℝ) (D : Y → ℕ) (ε : Y → ℝ)
    (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J))
    (v : Cell Y J → ℕ) (C : Finset ℝ) :=
  (∑ z ∈ (a ×ˢ b).filter (fun z => hit C (x (.inl (site r z))) (ε z.1)), v z) +
  ((extra a D).filter fun z => hit C (x (.inr z)) (ε z.1)).card

def optimum (x : Label Y J → ℝ) (D : Y → ℕ) (ε : Y → ℝ)
    (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J))
    (v : Cell Y J → ℕ) (n : ℕ) :=
  (∀ C, C.card ≤ b.card → actual x D ε a b r v C ≤ n) ∧
  (∃ C, C.card ≤ b.card ∧ actual x D ε a b r v C = n)

variable {a : Finset Y} {b : Finset J} {v : Cell Y J → ℕ} {r : Finset (Cell Y J)}
    {x : Label Y J → ℝ} {D : Y → ℕ} {ε : Y → ℝ} {R : ℝ}

theorem onePerCentre (sep : apart x R) {s : Finset (Label Y J)} {C : Finset ℝ}
    (live : ∀ i ∈ s, hit C (x i) R) : s.card ≤ C.card := by
  classical
  have lift (i : Label Y J) : ∃ c, i ∈ s → c ∈ C ∧ |x i - c| ≤ R := by
    by_cases h : i ∈ s
    · obtain ⟨c,hc,e⟩ := live i h
      exact ⟨c,fun _ => ⟨hc,e⟩⟩
    exact ⟨0,fun hm => (h hm).elim⟩
  choose f hf using lift
  apply card_le_card_of_injOn f
  · exact fun i hi => (hf i hi).1
  intro i hi j hj he
  exact sep i j (f j) (he ▸ (hf i hi).2) (hf j hj).2

theorem exactGeometry (sep : apart x R) (width : ∀ i, 0 ≤ ε i ∧ ε i ≤ R)
    (full : ∀ p ∈ a, 0 < D p → ∀ j ∈ b, 0 < v (p,j)) :
    optimum x D ε a b r v (best a b r v) := by
  classical
  have upper (C : Finset ℝ) (limit : C.card ≤ b.card) :
      actual x D ε a b r v C ≤ best a b r v := by
    let T := (domain a b).filter fun z => hit C (x (.inl z)) R
    let E := (extra a D).filter fun z => hit C (x (.inr z)) (ε z.1)
    let U : Finset (Label Y J) := (T.image Sum.inl) ∪ (E.image Sum.inr)
    have n : U.card = T.card + E.card := by
      have dis : Disjoint (T.image (Sum.inl : Loc Y J → Label Y J)) (E.image Sum.inr) := by
        apply disjoint_left.mpr
        intro z hz h
        obtain ⟨t,_,rfl⟩ := mem_image.mp hz
        obtain ⟨u,_,bad⟩ := mem_image.mp h
        contradiction
      rw [show U = _ from rfl,card_union_of_disjoint dis,card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
    have cap : T.card + E.card ≤ b.card := by
      rw [← n]
      apply le_trans _ limit
      apply onePerCentre sep
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp hj).2
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨c,hc,ok⟩ := (mem_filter.mp hj).2
      exact ⟨c,hc,ok.trans (width j.1).2⟩
    have row (he : 0 < E.card) : ∃ p ∈ a, ∀ j ∈ b, 0 < v (p,j) := by
      obtain ⟨i,hi⟩ := card_pos.mp he
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp (mem_filter.mp hi).1
      obtain ⟨k,hk,_⟩ := mem_image.mp h
      exact ⟨p,hp,full p hp (lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hk))⟩
    apply le_trans _ (fillSlots (r := r) (filter_subset ..) cap row)
    apply Nat.add_le_add_right
    apply sum_le_sum_of_subset
    intro z hz
    obtain ⟨m,c,hc,ok⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,mem_filter.mpr ⟨inDomain m,c,hc,ok.trans (width z.1).2⟩⟩
  refine ⟨upper,?_⟩
  obtain ⟨T,_,cap,e⟩ := attainsBest a b r v
  let C := T.image (fun t => x (.inl t))
  have ok : C.card ≤ b.card := card_image_le.trans cap
  refine ⟨C,ok,le_antisymm (upper C ok) ?_⟩
  rw [← e]
  apply le_trans _ (Nat.le_add_right ..)
  apply sum_le_sum_of_subset
  intro z hz
  obtain ⟨m,h⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨m,x (.inl (site r z)),mem_image_of_mem _ h,?_⟩
  simpa only [sub_self,abs_zero] using (width z.1).1

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
