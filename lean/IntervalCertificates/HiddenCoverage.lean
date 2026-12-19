import IntervalCertificates.BudgetBounds

namespace IntervalCertificates.Acoustic.Hidden
open Finset Budget
noncomputable section
variable {I L : Type} [DecidableEq L]

/-- Visible incidence of a site, with the other endpoints masked. -/
def visible (r : Finset L) (f : I → Finset L) (i : I) := f i ∩ r

def allowed (a : Finset I) (f : I → Finset L) (u : Finset L) :=
  a.filter fun i => f i ⊆ u

theorem allowedSub {a s : Finset I} {f : I → Finset L} {u : Finset L} :
    s ⊆ allowed a f u ↔ s ⊆ a ∧ s.biUnion f ⊆ u := by
  constructor
  · intro h
    refine ⟨fun _ hi => (mem_filter.mp (h hi)).1,?_⟩
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (h hi)).2 e
  rintro ⟨incl,c⟩ i hi
  exact mem_filter.mpr ⟨incl hi,fun _ t => c (mem_biUnion.mpr ⟨i,hi,t⟩)⟩

theorem visibleSub (r : Finset L) (f : I → Finset L) (s : Finset I) :
    s.biUnion (visible r f) ⊆ r := by
  intro x hx
  obtain ⟨_,_,e⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp e).2

theorem allSeen {r : Finset L} {f : I → Finset L} {s : Finset I} :
    r ⊆ s.biUnion f ↔ r.card ≤ (s.biUnion (visible r f)).card := by
  constructor
  · intro h
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp (h hx)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨e,hx⟩⟩
  intro h x hx
  have e := eq_of_subset_of_card_le (visibleSub r f s) h
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp (show x ∈ s.biUnion (visible r f) from e.symm ▸ hx)
  exact mem_biUnion.mpr ⟨i,hi,(mem_inter.mp u).1⟩

variable [DecidableEq I] {a t : Finset I} {f : I → Finset L} {r u : Finset L}

/-- A packing of visible pairs never needs a hidden endpoint. -/
theorem corePairs (small : ∀ i ∈ a, (f i).card ≤ 2) (sub : t ⊆ a)
    (full : Packed (visible r f) t) (ru : r ⊆ u) : t ⊆ allowed a f u := by
  intro i hi
  refine mem_filter.mpr ⟨sub hi,?_⟩
  have size := twoSlots (visible r f) (t.erase i) (fun j hj =>
    (card_le_card (inter_subset_left ..)).trans (small j (sub (mem_erase.mp hj).2)))
  rw [card_erase_of_mem hi] at size
  have pos := card_pos.mpr ⟨i,hi⟩
  have sum := card_union_le (visible r f i) ((t.erase i).biUnion (visible r f))
  rw [← biUnion_insert,insert_erase hi,show (t.biUnion (visible r f)).card = _ from full] at sum
  have sub' : visible r f i ⊆ f i := inter_subset_left ..
  have two := small i (sub hi)
  have e := eq_of_subset_of_card_le sub' (by omega)
  rw [← e]
  exact (inter_subset_right ..).trans ru

def pack (a : Finset I) (f : I → Finset L) (r : Finset L) :=
  (maxPairs (visible r f) a).choose

theorem covering (small : ∀ i ∈ a, (f i).card ≤ 2) (ru : r ⊆ u) (q : ℕ) :
    (∃ s ⊆ a, s.card = q ∧ r ⊆ s.biUnion f ∧ s.biUnion f ⊆ u) ↔
    r ⊆ (allowed a f u).biUnion f ∧
      r.card - (pack a f r).card ≤ q ∧ q ≤ (allowed a f u).card := by
  have p : MaximalPairs (visible r f) a (pack a f r) := (maxPairs _ _).choose_spec
  have ht := corePairs small p.1 p.2.1 ru
  have sub : allowed a f u ⊆ a := filter_subset ..
  have iff := exactPartial (visible r f) _ _ ht p.2.1
    (fun s h => p.2.2 s (h.trans sub))
    (fun i hi => (card_le_card (inter_subset_left ..)).trans (small i (sub hi))) r.card q
  have size := card_le_card (visibleSub r f (pack a f r))
  rw [show ((pack a f r).biUnion (visible r f)).card = _ from p.2.1] at size
  constructor
  · rintro ⟨s,hs,rfl,c,b⟩
    obtain ⟨x,y,_,w⟩ := iff.mp ⟨s,allowedSub.mpr ⟨hs,b⟩,rfl,allSeen.mp c⟩
    exact ⟨allSeen.mpr y,by omega,x⟩
  rintro ⟨c,hk,hm⟩
  obtain ⟨s,hs,hq,h⟩ := iff.mpr ⟨hm,allSeen.mp c,by omega,by omega⟩
  exact ⟨s,hs.trans sub,hq,allSeen.mpr h,(allowedSub.mp hs).2⟩

end
end IntervalCertificates.Acoustic.Hidden
