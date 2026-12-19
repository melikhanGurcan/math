import IntervalCertificates.BudgetNecessity

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section
variable {I L G : Type} [DecidableEq I] [DecidableEq L]

/-- The extra direct paths can fill any remaining quota, repeating a
    label freely once all labels have been reached. -/
theorem allocate [Fintype L] [Nonempty L] (H : Finset I) (C : Finset L) :
    ∃ a : I → L, min (Fintype.card L) (C.card + H.card) ≤ (C ∪ H.image a).card := by
  obtain ⟨l⟩ := ‹Nonempty L›
  induction H using Finset.induction_on with
  | empty => exact ⟨fun _ => l,by simp⟩
  | @insert i H hi ih =>
    obtain ⟨a,h⟩ := ih
    let U := C ∪ H.image a
    obtain ⟨x,hx⟩ : ∃ x : L, min (Fintype.card L) (U.card + 1) ≤ (insert x U).card := by
      by_cases e : U.card < Fintype.card L
      · obtain ⟨x,_,u⟩ := exists_mem_notMem_of_card_lt_card
          (show U.card < (univ : Finset L).card by simpa using e)
        exact ⟨x,by rw [card_insert_of_notMem u]; exact min_le_right ..⟩
      exact ⟨l,(min_le_left ..).trans ((le_of_not_gt e).trans (card_le_card (subset_insert ..)))⟩
    let b := fun j => if j = i then x else a j
    have hb : H.image b = H.image a := by
      apply image_congr
      intro j hj
      exact if_neg (show j ≠ i by rintro rfl; contradiction)
    refine ⟨b,?_⟩
    rw [image_insert, hb, union_insert,card_insert_of_notMem hi]
    have eq : b i = x := by simp [b]
    rw [eq]
    apply le_trans _ hx
    change min (Fintype.card L) (C.card + H.card) ≤ U.card at h
    omega

/-- A common readout used in the construction. All direct paths are kept,
    while echoes are kept only at the sites in P. -/
def assign (z : Room I L G) (P S : Finset I) (a : I → L) : Readout I L where
  A := S
  E := P
  a i := if i ∈ P then z.first i else a i
  b := z.last

omit [DecidableEq L] in
theorem costAssign (z : Room I L G) {P S : Finset I} (ps : P ⊆ S) (a : I → L) :
    loss (assign z P S a) S = S.card - P.card := by
  change (S \ S).card + (S \ P).card = _
  rw [card_sdiff_of_subset ps]
  simp

theorem hitsAssign (z : Room I L G) {P S : Finset I} (ps : P ⊆ S) (a : I → L) :
    P.biUnion (edge z) ∪ (S \ P).image a ⊆ S.biUnion (mask (assign z P S a)) := by
  intro l hl
  rcases mem_union.mp hl with e|e
  · obtain ⟨i,hp,h⟩ := mem_biUnion.mp e
    refine mem_biUnion.mpr ⟨i,ps hp,(mask_iff _ _ _).mpr ?_⟩
    rcases mem_insert.mp h with rfl|r
    · exact .inl ⟨ps hp, by simp [assign,hp]⟩
    exact .inr ⟨hp,mem_singleton.mp r⟩
  obtain ⟨i,h,rfl⟩ := mem_image.mp e
  obtain ⟨s,n⟩ := mem_sdiff.mp h
  exact mem_biUnion.mpr ⟨i,s,(mask_iff _ _ _).mpr (.inl ⟨s,by simp [assign,n]⟩)⟩

omit [DecidableEq L] in
theorem timeAssign [Fintype I] [DecidableEq G] {z : Room I L G}
    (sep : Separated z) {j : G} {P : Finset I} (sub : P ⊆ band z j)
    (S : Finset I) (a : I → L) (y : Bool) :
    Timed z (z.wall j) 0 (fun i => z.t ((assign z P S a).a i) - z.pos i)
      S y (assign z P S a) := by
  constructor
  · intro i _ _
    have h := abs_lt.mp (sep.noise y ((assign z P S a).a i))
    rw [abs_le,centre]
    constructor <;> linarith
  · intro i _ h
    change i ∈ P at h
    have g : z.tag i = j := (mem_filter.mp (sub h)).2
    have e := sep.length i
    rw [g] at e
    have n := abs_lt.mp (sep.noise y (z.last i))
    rw [abs_le,centre]
    simp only [assign,if_pos h]
    constructor <;> linarith

end
end IntervalCertificates.Acoustic.Budget
