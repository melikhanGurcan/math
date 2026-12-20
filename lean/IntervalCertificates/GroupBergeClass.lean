import IntervalCertificates.GroupBergeExchange

/- With no essential vertex, remove one class of the relation
   "no maximum matching misses both". No edge leaves that class,
   and one maximum matching misses precisely its distinguished label there. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut
noncomputable section
open scoped Classical

variable {V A B : Finset ℕ} {H T N : Edges} {x y z : ℕ}

def Exposable (H : Edges) (x : ℕ) :=
  ∃ T, Top H T ∧ x ∉ verts T

def cluster (V : Finset ℕ) (H : Edges) (x : ℕ) :=
  V.filter fun y => y = x ∨ ¬ ∃ T, Top H T ∧ x ∉ verts T ∧ y ∉ verts T

def Sealed (V A : Finset ℕ) (H : Edges) :=
  ∀ e ∈ H, e ⊆ A ∨ e ⊆ V \ A

theorem including (H : Edges) (hx : x ∈ V) : x ∈ cluster V H x :=
  mem_filter.mpr ⟨hx,Or.inl rfl⟩

theorem adjacent (sim : Simple V H) (free : ∀ u ∈ V, Exposable H u)
    (hy : y ∈ cluster V H x) (edge : ({y,z} : Finset ℕ) ∈ H) :
    z ∈ cluster V H x := by
  have hz : z ∈ V := (sim _ edge).1 (mem_insert_of_mem (mem_singleton_self z))
  refine mem_filter.mpr ⟨hz,?_⟩
  by_cases eq : z = x
  · exact Or.inl eq
  apply Or.inr
  rintro ⟨T,a,mx,mz⟩
  have net := netOf sim
  obtain ⟨yV,alt⟩ := mem_filter.mp hy
  rcases alt with h | h
  · exact net.independent a.sub a.size a.cov (h.symm ▸ mx) mz edge
  obtain ⟨N,b,my⟩ := free y yV
  obtain ⟨M,m,yM,s,_⟩ := exchange net a mx mz (Ne.symm eq) b my
  rcases s with s | s
  · exact h ⟨M,m,s,yM⟩
  · exact net.independent m.sub m.size m.cov yM s edge

theorem peelClass (sim : Simple V H) (free : ∀ u ∈ V, Exposable H u) (x : ℕ) :
    Sealed V (cluster V H x) H := by
  intro e he
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (sim e he).2
  by_cases p : u ∈ cluster V H x
  · exact Or.inl (insert_subset p (singleton_subset_iff.mpr (adjacent sim free p he)))
  · apply Or.inr
    intro a ha
    refine mem_sdiff.mpr ⟨(sim _ he).1 ha,?_⟩
    rcases mem_insert.mp ha with rfl | h
    · exact p
    · rw [mem_singleton] at h
      subst a
      exact fun z => p (adjacent sim free z (revEdge he))

theorem inPart (T : Edges) (A : Finset ℕ) : verts (inside T A) ⊆ A := by
  intro x hx
  obtain ⟨e,h,r⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).2 r

theorem nearPerfect (sim : Simple V H) (free : ∀ u ∈ V, Exposable H u)
    (hx : x ∈ V) (a : Top H T) (mx : x ∉ verts T) :
    (cluster V H x).card / 2 ≤ (inside T (cluster V H x)).card := by
  let C := cluster V H x
  have cover : C.erase x ⊆ verts (inside T C) := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    have must := (mem_filter.mp m).2.resolve_left ne
    have incident : y ∈ verts T := by
      by_contra my
      exact must ⟨T,a,mx,my⟩
    obtain ⟨e,h,r⟩ := mem_biUnion.mp incident
    have sub : e ⊆ C := (peelClass sim free x e (a.sub h)).resolve_right
      (fun outside => (mem_sdiff.mp (outside r)).2 m)
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨h,sub⟩,r⟩
  have b := card_le_card cover
  rw [card_erase_of_mem (including H hx)] at b
  change C.card - 1 ≤ (verts (inside T C)).card at b
  have u := twoSlots id (inside T C) fun _ m => (sim _ (a.sub (mem_filter.mp m).1)).2.le
  change (verts (inside T C)).card ≤ 2 * (inside T C).card at u
  change C.card / 2 ≤ (inside T C).card
  omega

theorem packedPart (sim : Simple V H) (a : Top H T) (A : Finset ℕ) :
    Packed id (inside T A) := by
  have ts : Simple V T := fun e h => sim e (a.sub h)
  have b := packedLower ts (packed a) (S:=inside T A) (filter_subset _ _)
  exact le_antisymm
    (twoSlots id _ fun _ m => (ts _ (mem_filter.mp m).1).2.le) b

theorem combine (sim : Simple V H) (a : Top H T) (A : Finset ℕ) :
    (inside T A).card + rank (inside H (V \ A)) ≤ rank H := by
  obtain ⟨N,b⟩ := topExists (inside H (V \ A))
  have n : N ⊆ H := b.sub.trans (filter_subset _ _)
  have pn : verts N ⊆ V \ A :=
    (biUnion_subset_biUnion_of_subset_left id b.sub).trans (inPart ..)
  have gap : Disjoint (verts (inside T A)) (verts N) :=
    disjoint_left.mpr fun _ p q => (mem_sdiff.mp (pn q)).2 (inPart _ _ p)
  have edges : Disjoint (inside T A) N := by
    apply disjoint_left.mpr
    intro e r q
    obtain ⟨x,u⟩ := nonemptyEdges sim _ (n q)
    exact disjoint_left.mp gap (mem_biUnion.mpr ⟨e,r,u⟩)
      (mem_biUnion.mpr ⟨e,q,u⟩)
  have mixed : Packed id (inside T A ∪ N) := by
    have l := packedPart sim a A
    have r := packed b
    have union : (inside T A ∪ N).biUnion id = (inside T A).biUnion id ∪ N.biUnion id := by
      ext
      simp only [mem_biUnion,mem_union,or_and_right,exists_or]
    unfold Packed at l r ⊢
    unfold verts at gap
    rw [union,card_union_of_disjoint gap,card_union_of_disjoint edges,l,r]
    omega
  have h := upper (T:=inside T A ∪ N) (union_subset ((filter_subset _ _).trans a.sub) n) mixed
  rwa [card_union_of_disjoint edges,b.size] at h

end
end IntervalCertificates.Acoustic.Capacity.Berge
