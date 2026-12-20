import IntervalCertificates.GroupCountLift

/- Projection in the reverse direction. Every perfect matching of the
   augmented graph uses exactly the prescribed number of original edges. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V J : Finset ℕ} {H T K : Edges} {N F : ℕ} {f : ℕ → ℕ}

theorem projected (sim : Simple V H) (dis : Disjoint J V)
    (perf : Perfect (V ∪ J) (augmented V J H) K)
    (partners : ∀ i ∈ J, f i ∈ V ∧ ({i,f i} : Finset ℕ) ∈ K) :
    K = lifted J (K ∩ H) f ∧ Pairing J (V \ verts (K ∩ H)) f := by
  have simple := augmentedSimple sim dis
  have eq : K = lifted J (K ∩ H) f := by
    ext e
    constructor
    · intro h
      rcases augmentedIff.mp (perf.sub h) with a | ⟨i,hi,x,_,rfl⟩
      · exact mem_union_left _ (mem_inter.mpr ⟨h,a⟩)
      have edge := sameEdge simple perf (partners i hi).2 h
        (mem_insert_self i _) (mem_insert_self i _)
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,edge⟩)
    · intro h
      rcases mem_union.mp h with a | g
      · exact (mem_inter.mp a).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      exact (partners i hi).2
  refine ⟨eq,?_,?_⟩
  · intro i hi j hj h
    have shared : f i ∈ ({j,f j} : Finset ℕ) :=
      mem_insert_of_mem (mem_singleton.mpr h)
    have edge := sameEdge simple perf (partners i hi).2 (partners j hj).2
      (mem_insert_of_mem (mem_singleton_self _)) shared
    have here : i ∈ ({j,f j} : Finset ℕ) := by rw [← edge]; exact mem_insert_self _ _
    rcases mem_insert.mp here with a | a
    · exact a
    exact (disjoint_left.mp dis hi ((mem_singleton.mp a).symm ▸ (partners j hj).1)).elim
  · ext x
    constructor
    · intro a
      obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      obtain ⟨v,e⟩ := partners i hi
      refine mem_sdiff.mpr ⟨v,?_⟩
      intro bad
      obtain ⟨u,hu,m⟩ := mem_biUnion.mp bad
      obtain ⟨k,h⟩ := mem_inter.mp hu
      have edge := sameEdge simple perf e k (mem_insert_of_mem (mem_singleton_self _)) m
      have here : i ∈ u := by rw [← edge]; exact mem_insert_self _ _
      exact disjoint_left.mp dis hi ((sim u h).1 here)
    · intro a
      obtain ⟨v,miss⟩ := mem_sdiff.mp a
      have h : x ∈ verts K := by rw [perf.cover]; exact mem_union_left _ v
      rw [eq,lifted,unionLabels,dummyLabels] at h
      exact (mem_union.mp ((mem_union.mp h).resolve_left miss)).resolve_left
        (fun j => disjoint_left.mp dis j v)

theorem perfectIff (sim : Simple V H) (dis : Disjoint J V)
    (size : J.card = V.card - 2 * required N F H) :
    Perfect (V ∪ J) (augmented V J H) K ↔
      ∃ T f, T ∈ seeds N F H ∧ Pairing J (V \ verts T) f ∧ K = lifted J T f := by
  constructor
  · intro perf
    obtain ⟨g,u⟩ := dummyFunction sim dis perf
    obtain ⟨eq,p⟩ := projected sim dis perf u
    have simple : Simple (V ∪ J) K := fun e h => augmentedSimple sim dis e (perf.sub h)
    have packed := packedSubfamily simple perf.pack (show K ∩ H ⊆ K from inter_subset_left)
    refine ⟨K ∩ H,g,seedIff.mpr ⟨inter_subset_right,packed,?_⟩,p,eq⟩
    have sub := (labelsMono (show K ∩ H ⊆ H from inter_subset_right)).trans (labelsInside sim)
    have eqn := card_sdiff_add_card_eq_card sub
    rw [← p.onto,card_image_of_injOn p.inj] at eqn
    change (verts (K ∩ H)).card = 2 * (K ∩ H).card at packed
    have le := twoRequired sim N F
    omega
  · rintro ⟨T,g,h,p,rfl⟩
    obtain ⟨sub,a,_⟩ := seedIff.mp h
    exact liftedPerfect sim dis sub a p

theorem originalOnly (sim : Simple V H) (dis : Disjoint J V) (sub : T ⊆ H)
    (f : ℕ → ℕ) : lifted J T f ∩ H = T := by
  ext e
  constructor
  · intro m
    obtain ⟨a,h⟩ := mem_inter.mp m
    rcases mem_union.mp a with t | d
    · exact t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp d
    exact (disjoint_left.mp dis hi ((sim _ h).1 (mem_insert_self _ _))).elim
  · exact fun t => mem_inter.mpr ⟨mem_union_left _ t,sub t⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
