import IntervalCertificates.BudgetAlignment

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section
variable {I L G : Type} [DecidableEq I] [DecidableEq L]

omit [DecidableEq L] in
theorem payDrop (S P : Finset I) (p : Bool → Readout I L)
    (allPairs : ∀ i ∈ S, Paired p i → i ∈ P) (y : Bool) :
    (S \ P).card ≤ loss (p y) S := by
  have u : S \ P ⊆ S \ (p y).A ∪ S \ (p y).E := by
    intro i hi
    obtain ⟨s,n⟩ := mem_sdiff.mp hi
    by_cases a : i ∈ (p y).A
    · have e : i ∉ (p y).E := fun h => n (allPairs i s ⟨y,a,h⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨s,e⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨s,a⟩)
  exact (card_le_card u).trans (card_union_le ..)

theorem unpairedSlot (p : Bool → Readout I L) (i : I) (h : ¬Paired p i) (y : Bool) :
    (mask (p y) i).card ≤ 1 := by
  by_cases a : i ∈ (p y).A
  · have e : i ∉ (p y).E := fun e => h ⟨y,a,e⟩
    simp [mask,a,e]
  by_cases e : i ∈ (p y).E <;> simp [mask,a,e]

theorem hitsLe (S P : Finset I) (p : Bool → Readout I L) (z : Room I L G)
    (allPairs : ∀ i ∈ S, Paired p i → i ∈ P) (y : Bool)
    (paired : ∀ i ∈ P, mask (p y) i ⊆ edge z i) :
    (S.biUnion (mask (p y))).card ≤ (P.biUnion (edge z)).card + (S \ P).card := by
  have sub : S.biUnion (mask (p y)) ⊆
      P.biUnion (edge z) ∪ (S \ P).biUnion (mask (p y)) := by
    intro b hb
    obtain ⟨i,s,h⟩ := mem_biUnion.mp hb
    by_cases a : i ∈ P
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,a,paired i a h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨s,a⟩,h⟩)
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ S \ P, (mask (p y) i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S \ P, 1 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨s,n⟩ := mem_sdiff.mp hi
      exact unpairedSlot p i (fun h => n (allPairs i s h)) y
    _ = _ := by simp

omit [DecidableEq I] in
theorem edgeTwo (z : Room I L G) (i : I) : (edge z i).card ≤ 2 :=
  (card_insert_le ..).trans (by simp)

variable [Fintype I] [Fintype L] [DecidableEq G]

def matching (z : Room I L G) (j : G) : Finset I :=
  (maxPairs (edge z) (band z j)).choose

omit [DecidableEq I] [Fintype L] in
theorem maxMatching (z : Room I L G) (j : G) :
    MaximalPairs (edge z) (band z j) (matching z j) :=
  (maxPairs (edge z) (band z j)).choose_spec

def permits (z : Room I L G) (d f : Bool → ℕ) (q : ℕ) (j : G) : Prop :=
  Admitted (Fintype.card L) (Fintype.card I) (cap d) (cap f)
    (band z j).card ((band z j).biUnion (edge z)).card (matching z j).card q

/-- Necessity permits asymmetric budgets and arbitrary independent shifts.
    The tightest loss and hit constraints may be at different receivers. -/
theorem necessary [Nonempty G] {z : Room I L G} (sep : Separated z)
    {d f : Bool → ℕ} {q : ℕ} (ok : Feasible z d f q) :
    ∃ j, permits z d f q j := by
  classical
  obtain ⟨W,c,e,S,p,hq,lo,hi,hc,w⟩ := ok
  have ht : ∀ y, Timed z W c e S y (p y) := fun y => (w y).1
  let P := S.filter (Paired p)
  have allPairs : ∀ i ∈ S, Paired p i → i ∈ P :=
    fun i s h => mem_filter.mpr ⟨s,h⟩
  have sub : P ⊆ S := filter_subset _ _
  obtain ⟨j,hj⟩ := singleGroup sep lo hi ht
  have group : P ⊆ band z j := by
    intro i h
    obtain ⟨s,u⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,hj i s u⟩
  have drop : (S \ P).card ≤ cap d := by
    obtain ⟨y,r⟩ := cap_at d
    rw [r]
    exact (payDrop S P p allPairs y).trans (w y).2.1
  have required : Fintype.card L - cap f ≤ (P.biUnion (edge z)).card + (S \ P).card := by
    obtain ⟨y,r⟩ := cap_at f
    rw [r]
    apply (w y).2.2.trans (hitsLe S P p z allPairs y ?_)
    intro i h
    obtain ⟨s,u⟩ := mem_filter.mp h
    exact pairedMask sep lo hi hc ht s u _
  have mx := maxMatching z j
  obtain ⟨_,hv,htwo,hone⟩ :=
    (exactPartial _ _ _ mx.1 mx.2.1 mx.2.2 (fun i _ => edgeTwo z i)
      (P.biUnion (edge z)).card P.card).mp ⟨P,group,rfl,le_rfl⟩
  have eq : q = P.card + (S \ P).card := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  exact ⟨j,fromSplit (hq ▸ card_le_univ S) eq (card_le_card group) drop
    (required.trans (Nat.add_le_add_right hv _))
    (required.trans (Nat.add_le_add_right htwo _))
    (required.trans (Nat.add_le_add_right hone _))⟩

end
end IntervalCertificates.Acoustic.Budget
