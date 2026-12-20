import IntervalCertificates.ParitySegment

/- The interval between nested selections is the entire family of
balanced selections in a residual network. Its rank is relative rank. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {A B X F : Finset E} {I : Finset V} {s t v : V}

variable {R : Type} [LinearOrder R] {p : V → R} {e : E}

def interval (L : Finset (Finset E)) (A B : Finset E) :=
  L.filter fun X => A ⊆ X ∧ X ⊆ B

theorem diffNonempty (lt : A ⊂ B) : (B \ A).Nonempty := by
  obtain ⟨e,u,v⟩ := not_subset.mp lt.2
  exact ⟨e,mem_sdiff.mpr ⟨u,v⟩⟩

theorem diffRising (h : Rising g F p) (b : B ⊆ F) : Rising g (B \ A) p :=
  fun e m => h e (b (mem_sdiff.mp m).1)

theorem disjointBase (b : X ⊆ B \ A) : Disjoint A X :=
  disjoint_left.mpr fun _ m r => (mem_sdiff.mp (b r)).2 m

theorem intervalImage (a : Balanced g I A) (sub : A ⊆ B) (bf : B ⊆ F) :
    interval (selections g F I) A B =
      (selections g (B \ A) (fresh g I A)).image (fun X => A ∪ X) := by
  ext X
  simp only [interval,selections,mem_filter,mem_powerset,mem_image]
  constructor
  · rintro ⟨⟨_,b⟩,ax,xb⟩
    exact ⟨X \ A,⟨fun _ m => mem_sdiff.mpr ⟨xb (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩,
      removeBalanced a b ax⟩,union_sdiff_of_subset ax⟩
  rintro ⟨Y,⟨s,b⟩,rfl⟩
  have q : A ∪ Y ⊆ B := union_subset sub (fun _ m => (mem_sdiff.mp (s m)).1)
  exact ⟨⟨q.trans bf,(residualBalance a).mpr b⟩,subset_union_left,q⟩

theorem intervalMap (g : Network V E) (A B : Finset E) (I : Finset V) :
    Set.InjOn (fun X => A ∪ X) ↑(selections g (B \ A) (fresh g I A)) := by
  have left (X : Finset E) (m : X ∈ selections g (B \ A) (fresh g I A)) :
      (A ∪ X) \ A = X := by
    have sub := mem_powerset.mp (mem_filter.mp m).1
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨r,u⟩ => r.resolve_left u,
      fun u => ⟨.inr u,(mem_sdiff.mp (sub u)).2⟩⟩
  intro X x Y y z
  exact (left X x).symm.trans ((congrArg (fun U => U \ A) z).trans (left Y y))

theorem intervalSum (h : Rising g F p) (a : A ∈ selections g F I)
    (b : B ∈ selections g F I) (lt : A ⊂ B) :
    (∑ X ∈ interval (selections g F I) A B, (-1 : ℤ)^(rank g I X - rank g I A)) = 0 := by
  have ca := (mem_filter.mp a).2
  obtain ⟨u,cb⟩ := mem_filter.mp b
  have bf := mem_powerset.mp u
  have l := risingLive (diffRising h bf) (removeBalanced ca cb lt.1) (diffNonempty lt)
  rw [intervalImage ca lt.1 bf,sum_image (intervalMap g A B I)]
  refine Eq.trans (sum_congr rfl ?_) (signedSelections l)
  intro X m
  have sub := mem_powerset.mp (mem_filter.mp m).1
  rw [rankSplit g I (disjointBase sub),Nat.add_sub_cancel_left,signRank]

theorem positiveRank (h : Rising g F p) (b : Balanced g I F) (m : F.Nonempty) :
    0 < rank g I F := by
  have rev : Rising (reverse g) F (fun v => OrderDual.toDual (p v)) := h
  have bal : Balanced (reverse g) I F := fun v i => (b v i).symm
  obtain ⟨e,u,z⟩ := startEdge rev bal m
  have sub : touched g I F ⊆ (F.erase e).image g.dst := by
    intro v k
    obtain ⟨i,a,f,y⟩ := mem_filter.mp k
    have ne : a ≠ e := by
      rintro rfl
      exact z (y.symm ▸ i : g.dst a ∈ I)
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,f⟩,y⟩
  have c := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem u] at c
  have q := card_pos.mpr m
  unfold rank
  omega

theorem rankStrict (h : Rising g F p) (a : A ∈ selections g F I)
    (b : B ∈ selections g F I) (lt : A ⊂ B) :
    rank g I A < rank g I B := by
  obtain ⟨s,z⟩ := mem_filter.mp b
  have r := positiveRank (diffRising h (mem_powerset.mp s))
    (removeBalanced (mem_filter.mp a).2 z lt.1) (diffNonempty lt)
  have x := rankSplit g I (disjointBase (Subset.refl (B \ A)))
  rw [union_sdiff_of_subset lt.1] at x
  omega

theorem increaseOne (h : Rising g F p) (a : A ∈ selections g F I)
    (b : B ∈ selections g F I) (lt : A ⊂ B) :
    ∃ X ∈ selections g F I, A ⊂ X ∧ X ⊆ B ∧ rank g I X = rank g I A + 1 := by
  obtain ⟨s,z⟩ := mem_filter.mp b
  have ca := (mem_filter.mp a).2
  have bf := mem_powerset.mp s
  obtain ⟨Y,sub,⟨e,m⟩,bal,r⟩ := unitStep (diffRising h bf)
    (removeBalanced ca z lt.1) (diffNonempty lt)
  have t : A ∪ Y ⊆ B := union_subset lt.1 (fun _ u => (mem_sdiff.mp (sub u)).1)
  refine ⟨A ∪ Y,mem_filter.mpr ⟨mem_powerset.mpr (t.trans bf),(residualBalance ca).mpr bal⟩,
    ⟨subset_union_left,fun j => (mem_sdiff.mp (sub m)).2 (j (mem_union_right _ m))⟩,t,?_⟩
  rw [rankSplit g I (disjointBase sub),r]

end
end IntervalCertificates.PathParity
