import IntervalCertificates.GroupCountDual

/- Realize the assignment as an ordinary perfect matching. Original
   labels V and dummy labels J are disjoint finite sets of naturals. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V J : Finset ℕ} {H T K : Edges} {N F i x : ℕ} {f : ℕ → ℕ}

def augmented (V J : Finset ℕ) (H : Edges) :=
  H ∪ J.biUnion fun i => V.image fun x => ({i,x} : Finset ℕ)

def dummyEdges (J : Finset ℕ) (f : ℕ → ℕ) :=
  J.image fun i => ({i,f i} : Finset ℕ)

def lifted (J : Finset ℕ) (T : Edges) (f : ℕ → ℕ) := T ∪ dummyEdges J f

theorem augmentedIff {e : Finset ℕ} :
    e ∈ augmented V J H ↔ e ∈ H ∨ ∃ i ∈ J, ∃ x ∈ V, ({i,x} : Finset ℕ) = e := by
  simp only [augmented,mem_union,mem_biUnion,mem_image]

theorem augmentedSimple (sim : Simple V H) (dis : Disjoint J V) :
    Simple (V ∪ J) (augmented V J H) := by
  intro e h
  rcases augmentedIff.mp h with m | ⟨i,hi,x,hx,rfl⟩
  · exact ⟨(sim e m).1.trans subset_union_left,(sim e m).2⟩
  have ne : i ≠ x := fun e => disjoint_left.mp dis hi (e.symm ▸ hx)
  exact ⟨insert_subset (mem_union_right _ hi) (singleton_subset_iff.mpr (mem_union_left _ hx)),
    by simp [ne]⟩

theorem twoRequired (sim : Simple V H) (N F : ℕ) : 2 * required N F H ≤ V.card := by
  obtain ⟨T,seed⟩ := seedsNonempty sim N F
  obtain ⟨h,p,m⟩ := seedIff.mp seed
  change (verts T).card = 2 * T.card at p
  rw [← m,← p]
  exact card_le_card ((labelsMono h).trans (labelsInside sim))

theorem pairingSize (sim : Simple V H) (size : J.card = V.card - 2 * required N F H)
    (seed : T ∈ seeds N F H) : J.card = (V \ verts T).card := by
  obtain ⟨h,p,m⟩ := seedIff.mp seed
  change (verts T).card = 2 * T.card at p
  rw [card_sdiff_of_subset ((labelsMono h).trans (labelsInside sim)),p,m,size]

theorem pairingExists (sim : Simple V H) (size : J.card = V.card - 2 * required N F H)
    (seed : T ∈ seeds N F H) : ∃ f, Pairing J (V \ verts T) f := by
  have eq := pairingSize sim size seed
  obtain ⟨f,h⟩ := imageOfSize eq
  exact ⟨f,card_image_iff.mp (by rw [h,eq]),h⟩

theorem Pairing.maps (p : Pairing J (V \ verts T) f) (hi : i ∈ J) : f i ∈ V \ verts T :=
  p.onto ▸ (show f i ∈ J.image f from mem_image_of_mem f hi)

theorem dummyLabels (J : Finset ℕ) (f : ℕ → ℕ) : verts (dummyEdges J f) = J ∪ J.image f := by
  ext x
  rw [verts,mem_biUnion,mem_union,mem_image]
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    rcases mem_insert.mp h with rfl | eq
    · exact Or.inl hi
    exact Or.inr ⟨i,hi,(mem_singleton.mp eq).symm⟩
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact mem_biUnion.mp (nodes (show ({x,f x} : Finset ℕ) ∈ dummyEdges J f from
        mem_image_of_mem (fun a => ({a,f a} : Finset ℕ)) h)).1
    exact mem_biUnion.mp (nodes (show ({i,f i} : Finset ℕ) ∈ dummyEdges J f from
      mem_image_of_mem (fun a => ({a,f a} : Finset ℕ)) hi)).2

theorem liftedPerfect (sim : Simple V H) (dis : Disjoint J V) (sub : T ⊆ H)
    (pack : Packed id T) (p : Pairing J (V \ verts T) f) :
    Perfect (V ∪ J) (augmented V J H) (lifted J T f) := by
  have small := (labelsMono sub).trans (labelsInside sim)
  have cover : verts (lifted J T f) = V ∪ J := by
    rw [lifted,unionLabels,dummyLabels,p.onto,union_comm J,← union_assoc,
      union_comm (verts T),sdiff_union_of_subset small]
  have inc : lifted J T f ⊆ augmented V J H := by
    intro e he
    apply augmentedIff.mpr
    rcases mem_union.mp he with m | h
    · exact Or.inl (sub m)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨i,hi,f i,(mem_sdiff.mp (p.maps hi)).1,rfl⟩
  refine ⟨inc,?_,cover⟩
  change (verts (lifted J T f)).card = 2 * (lifted J T f).card
  apply le_antisymm (twoSlots id _ fun e h => (augmentedSimple sim dis e (inc h)).2.le)
  have n : J.card = (V \ verts T).card := by rw [← p.onto,card_image_of_injOn p.inj]
  have count := card_sdiff_add_card_eq_card small
  have le : (lifted J T f).card ≤ T.card + J.card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  change (verts T).card = 2 * T.card at pack
  change _ ≤ (verts (lifted J T f)).card
  rw [cover,card_union_of_disjoint dis.symm]
  omega

theorem sameEdge (sim : Simple V H) (perfect : Perfect V H K) {a b : Finset ℕ}
    (ha : a ∈ K) (hb : b ∈ K) (p : x ∈ a) (q : x ∈ b) : a = b := by
  have simple : Simple V K := fun _ h => sim _ (perfect.sub h)
  by_contra ne
  exact disjoint_left.mp (packedDistinct simple perfect.pack ha hb ne) p q

theorem dummyFunction (sim : Simple V H) (dis : Disjoint J V)
    (perf : Perfect (V ∪ J) (augmented V J H) K) :
    ∃ f : ℕ → ℕ, ∀ i ∈ J, f i ∈ V ∧ ({i,f i} : Finset ℕ) ∈ K := by
  have one (i : ℕ) : ∃ x : ℕ, i ∈ J → x ∈ V ∧ ({i,x} : Finset ℕ) ∈ K := by
    by_cases hi : i ∈ J
    case neg => exact ⟨0,fun h => (hi h).elim⟩
    have m : i ∈ verts K := by rw [perf.cover]; exact mem_union_right _ hi
    obtain ⟨e,h,r⟩ := mem_biUnion.mp m
    rcases augmentedIff.mp (perf.sub h) with a | ⟨j,_,x,hx,rfl⟩
    · exact (disjoint_left.mp dis hi ((sim e a).1 r)).elim
    rcases mem_insert.mp r with rfl | eq
    · exact ⟨x,fun _ => ⟨hx,h⟩⟩
    exact (disjoint_left.mp dis hi ((mem_singleton.mp eq).symm ▸ hx)).elim
  exact ⟨fun i => (one i).choose,fun i => (one i).choose_spec⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
