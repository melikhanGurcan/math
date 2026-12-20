import IntervalCertificates.GroupCountDirect

/- Every feasible lower graph contains a small core. The unmatched
   incidences use distinct edges, including when the matching is
   smaller than a maximum but the incident quota is nearly met. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V X : Finset ℕ} {H L T C : Edges} {r k t : ℕ}

structure IncidenceCore (r k : ℕ) (C : Edges) : Prop where
  size : C.card = r + k
  matched : r ≤ rank C
  labels : 2*r + k ≤ (verts C).card

structure CoreData (H T : Edges) (X : Finset ℕ) (r k : ℕ) : Prop where
  inc : T ⊆ H
  pairs : Packed id T
  count : T.card = r
  sub : X ⊆ verts H \ verts T
  quota : X.card = k

theorem coreDataOfQuotas (sim : Simple V H) (m : r ≤ rank H)
    (v : t ≤ (verts H).card) :
    ∃ T X, CoreData H T X r (t - 2*r) := by
  obtain ⟨T,h,p,c⟩ := matchingOfSize sim m
  have enough : t - 2*r ≤ (verts H \ verts T).card := by
    rw [card_sdiff_of_subset (labelsMono h)]
    change (verts T).card = 2 * T.card at p
    omega
  obtain ⟨X,_,s,u⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) enough
  exact ⟨T,X,⟨h,p,c,s,u⟩⟩

theorem coreRepresentatives (sim : Simple V H) (a : CoreData H T X r k)
    (safe : k ≤ 1 ∨ rank H ≤ r) {g : ℕ → Finset ℕ}
    (pick : ∀ x ∈ X, g x ∈ H ∧ x ∈ g x) :
    Set.InjOn g ↑X ∧ Disjoint T (X.image g) := by
  constructor
  · intro x hx y hy eq
    by_contra ne
    have sub : ({x,y} : Finset ℕ) ⊆ X :=
      insert_subset hx (singleton_subset_iff.mpr hy)
    have small := card_le_card sub
    rw [card_insert_of_notMem (by simpa using ne : x ∉ ({y} : Finset ℕ)),
      card_singleton,a.quota] at small
    have sz := a.count
    have maxed := upper a.inc a.pairs
    have top : T.card = rank H := by omega
    have p := a.pairs
    change (verts T).card = 2 * T.card at p
    have edge : ({x,y} : Finset ℕ) = g x := by
      have left : ({x,y} : Finset ℕ) ⊆ g x := insert_subset (pick x hx).2
        (singleton_subset_iff.mpr (eq.symm ▸ (pick y hy).2))
      apply eq_of_subset_of_card_le left
      rw [(sim _ (pick x hx).1).2,card_insert_of_notMem
        (by simpa using ne : x ∉ ({y} : Finset ℕ)),card_singleton]
    exact (netOf sim).independent a.inc top (by rw [← top]; exact p)
      (mem_sdiff.mp (a.sub hx)).2 (mem_sdiff.mp (a.sub hy)).2
      (edge.symm ▸ (pick x hx).1)
  · apply disjoint_left.mpr
    intro e m h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp (a.sub hx)).2 (mem_biUnion.mpr ⟨g x,m,(pick x hx).2⟩)

theorem realizeCore (sim : Simple V H) (a : CoreData H T X r k)
    (safe : k ≤ 1 ∨ rank H ≤ r) {g : ℕ → Finset ℕ}
    (pick : ∀ x ∈ X, g x ∈ H ∧ x ∈ g x) :
    T ∪ X.image g ⊆ H ∧ IncidenceCore r k (T ∪ X.image g) := by
  obtain ⟨inj,dis⟩ := coreRepresentatives sim a safe pick
  have sub : X.image g ⊆ H := by
    intro e h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (pick x hx).1
  refine ⟨union_subset a.inc sub,?_,a.count.ge.trans (upper subset_union_left a.pairs),?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injOn inj,a.count,a.quota]
  · have outside : Disjoint X (verts T) :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (a.sub h)).2
    have s : X ⊆ verts (X.image g) :=
      fun x hx => mem_biUnion.mpr ⟨g x,mem_image_of_mem _ hx,(pick x hx).2⟩
    have le := card_le_card (union_subset_union (Subset.refl (verts T)) s)
    have p := a.pairs
    change (verts T).card = 2 * T.card at p
    rw [card_union_of_disjoint outside.symm,p,a.count,a.quota] at le
    rwa [unionLabels]

theorem extractCore (sim : Simple V H) (m : r ≤ rank H)
    (v : t ≤ (verts H).card) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r) :
    ∃ C ⊆ H, IncidenceCore r (t - 2*r) C := by
  obtain ⟨T,X,a⟩ := coreDataOfQuotas sim m v
  have one (x : ℕ) : ∃ e, x ∈ X → e ∈ H ∧ x ∈ e := by
    by_cases h : x ∈ X
    · obtain ⟨e,p,q⟩ := mem_biUnion.mp (mem_sdiff.mp (a.sub h)).1
      exact ⟨e,fun _ => ⟨p,q⟩⟩
    exact ⟨∅,fun j => (h j).elim⟩
  exact ⟨_,realizeCore sim a safe (g:=fun x => (one x).choose) fun x => (one x).choose_spec⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
