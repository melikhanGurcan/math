import IntervalCertificates.GroupCountPiece
import IntervalCertificates.GroupCountDummy

/- Swapping one connected component of two maximum matchings. The
   local sizes agree, and replacing the old local edges loses at most
   one incident label even in the presence of compulsory edges. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V : Finset ℕ} {H T M A B S E : Edges}

def splice (T M S : Edges) := (T \ S) ∪ (M ∩ S)

theorem restrictPacked (sim : Simple V H) (a : Top H T) (sub : A ⊆ T) : Packed id A := by
  have simpT : Simple V T := fun e h => sim e (a.sub h)
  exact le_antisymm (twoSlots id A fun e h => (simpT e (sub h)).2.le)
    (packedLower simpT (packed a) sub)

theorem spliceCard (T M S : Edges) :
    (splice T M S).card = (T \ S).card + (M ∩ S).card :=
  card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_inter.mp b).2)

theorem spliceSelf (T S : Edges) : splice T T S = T := by
  ext
  simp only [splice,mem_union,mem_inter,mem_sdiff]
  tauto

theorem splicePacked (sim : Simple V H) (a : Top H T) (b : Top H M)
    (part : Piece (T ∪ M) S) :
    splice T M S ⊆ H ∧ Packed id (splice T M S) := by
  have left : T \ S ⊆ (T ∪ M) \ S := by
    intro e h
    obtain ⟨t,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_left _ t,n⟩
  have gap : Disjoint (verts (T \ S)) (verts (M ∩ S)) :=
    part.2.symm.mono (labelsMono left) (labelsMono inter_subset_right)
  have l : (verts (T \ S)).card = 2 * (T \ S).card := restrictPacked sim a sdiff_subset
  have r : (verts (M ∩ S)).card = 2 * (M ∩ S).card := restrictPacked sim b inter_subset_left
  refine ⟨union_subset (sdiff_subset.trans a.sub) (inter_subset_left.trans b.sub),?_⟩
  change (verts (splice T M S)).card = 2 * (splice T M S).card
  rw [spliceCard,splice,unionLabels,card_union_of_disjoint gap,l,r,Nat.mul_add]

theorem localEqual (sim : Simple V H) (a : Top H T) (b : Top H M)
    (part : Piece (T ∪ M) S) : (T ∩ S).card = (M ∩ S).card := by
  obtain ⟨t,p⟩ := splicePacked sim a b part
  obtain ⟨m,q⟩ := splicePacked sim b a (S:=S) (by rw [union_comm]; exact part)
  have atMost := upper t p
  have reverse := upper m q
  have wholeT := spliceCard T T S
  have wholeM := spliceCard M M S
  rw [spliceSelf,a.size] at wholeT
  rw [spliceSelf,b.size] at wholeM
  rw [spliceCard] at atMost reverse
  omega

theorem spliceTop (sim : Simple V H) (a : Top H T) (b : Top H M)
    (part : Piece (T ∪ M) S) : Top H (splice T M S) := by
  obtain ⟨t,p⟩ := splicePacked sim a b part
  have eq : (splice T M S).card = rank H := by
    rw [spliceCard,← localEqual sim a b part,← spliceCard,spliceSelf,a.size]
  exact ⟨t,eq,by rw [← eq]; exact p⟩

theorem spliceOverlap (T M S E : Edges) :
    (splice T M S ∩ E).card = ((T \ S) ∩ E).card + ((M ∩ S) ∩ E).card := by
  have eq : splice T M S ∩ E = ((T \ S) ∩ E) ∪ ((M ∩ S) ∩ E) := by
    ext
    simp only [splice,mem_union,mem_inter,or_and_right]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (mem_inter.mp a).1).2 (mem_inter.mp (mem_inter.mp b).1).2

theorem spliceLoss (sim : Simple V H) (a : Top H T) (b : Top H M)
    (part : Piece (T ∪ M) S) (linked : Linked S) (E : Edges) :
    (verts (E ∪ T)).card ≤ (verts (E ∪ splice T M S)).card + 1 := by
  have inside : S ⊆ H := part.1.trans (union_subset a.sub b.sub)
  have size := linkedBound (V:=V) (fun e h => sim e (inside h)) linked
  have sub : S ⊆ (T ∩ S) ∪ (M ∩ S) := by
    intro e h
    rcases mem_union.mp (part.1 h) with t | m
    · exact mem_union_left _ (mem_inter.mpr ⟨t,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨m,h⟩)
  have edges := (card_le_card sub).trans (card_union_le ..)
  rw [localEqual sim a b part] at edges
  have incl : E ∪ T ⊆ (E ∪ splice T M S) ∪ S := by
    intro e h
    rcases mem_union.mp h with m | m
    · exact mem_union_left _ (mem_union_left _ m)
    by_cases k : e ∈ S
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨m,k⟩)))
  have bound := card_le_card (labelsMono incl)
  rw [unionLabels (E ∪ splice T M S) S] at bound
  have keep : M ∩ S ⊆ E ∪ splice T M S := subset_union_right.trans subset_union_right
  have meet := card_le_card (inter_subset_inter (labelsMono keep)
    (labelsMono (show M ∩ S ⊆ S from inter_subset_right)))
  rw [inter_self] at meet
  have pack : (verts (M ∩ S)).card = 2 * (M ∩ S).card := restrictPacked sim b inter_subset_left
  have count := card_union_add_card_inter (verts (E ∪ splice T M S)) (verts S)
  omega

/-- Whenever another maximum matching has larger overlap, there is
    a one-component improvement that sacrifices at most one label. -/
theorem improveTop (sim : Simple V H) (a : Top H T) (b : Top H M)
    (better : (T ∩ E).card < (M ∩ E).card) :
    ∃ Q, Top H Q ∧ (T ∩ E).card < (Q ∩ E).card ∧
      (verts (E ∪ T)).card ≤ (verts (E ∪ Q)).card + 1 := by
  obtain ⟨S,p,g,c⟩ := improvingPiece better
  refine ⟨splice T M S,spliceTop sim a b p,?_,spliceLoss sim a b p c E⟩
  have old := spliceOverlap T T S E
  rw [spliceSelf] at old
  rw [old,spliceOverlap]
  exact Nat.add_lt_add_left g _

end
end IntervalCertificates.Acoustic.Capacity.Berge
