import IntervalCertificates.GroupCutTable
import IntervalCertificates.GroupCoverClique

/- Keep every edge meeting the separator and every internal edge.
   A matching in this graph uses at most one edge per separator label
   and at most floor(|A|/2) additional edges for each block A. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset Fill Budget
noncomputable section

variable {V R A : Finset ℕ} {E Z P H T S : Edges}

def Simple (V : Finset ℕ) (Z : Edges) := ∀ e ∈ Z, e ⊆ V ∧ e.card = 2

def saturate (Z : Edges) (R : Finset ℕ) (P : Edges) :=
  (Z \ inside Z R) ∪ internalEdges Z P

theorem nonemptyEdges (sim : Simple V Z) : Proper Z := by
  intro e he
  apply card_pos.mp
  rw [(sim e he).2]
  decide

theorem saturation (mask : E ⊆ Z) (v : Valid E R P) :
    E ⊆ saturate Z R P ∧ saturate Z R P ⊆ Z ∧
    (saturate Z R P).card = Z.card - (inside Z R).card + (internalEdges Z P).card := by
  obtain ⟨lo,hi⟩ := internalBounds mask v
  have sub : inside Z R ⊆ Z := filter_subset _ _
  refine ⟨?_,?_,?_⟩
  · intro e he
    by_cases b : e ⊆ R
    · exact mem_union_right _ (lo (mem_filter.mpr ⟨he,b⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mask he,fun h => b (mem_filter.mp h).2⟩)
  · exact union_subset sdiff_subset (hi.trans sub)
  · have d : Disjoint (Z \ inside Z R) (internalEdges Z P) :=
      disjoint_left.mpr fun _ h b => (mem_sdiff.mp h).2 (hi b)
    rw [saturate,card_union_of_disjoint d,card_sdiff_of_subset sub]

theorem packedLower (sim : Simple V T) (packed : Packed id T) (sub : S ⊆ T) :
    2 * S.card ≤ (verts S).card := by
  have cover : T.biUnion id ⊆ (verts S) ∪ (T \ S).biUnion id := by
    intro x hx
    obtain ⟨e,h,r⟩ := mem_biUnion.mp hx
    by_cases s : e ∈ S
    · exact mem_union_left _ (mem_biUnion.mpr ⟨e,s,r⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨h,s⟩,r⟩)
  have a := (card_le_card cover).trans (card_union_le ..)
  have b := twoSlots id (T \ S) fun e h => (sim e (mem_sdiff.mp h).1).2.le
  rw [card_sdiff_of_subset sub] at b
  have := card_le_card sub
  unfold Packed at packed
  omega

theorem insideBound (sim : Simple V T) (packed : Packed id T) (A : Finset ℕ) :
    (inside T A).card ≤ A.card / 2 := by
  have sub : verts (inside T A) ⊆ A := by
    intro x hx
    obtain ⟨e,h,r⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).2 r
  have q := (packedLower sim packed (S:=inside T A) (filter_subset _ _)).trans (card_le_card sub)
  omega

theorem outsideBound (sim : Simple V T) (packed : Packed id T) (R : Finset ℕ) :
    (T \ inside T R).card ≤ (V \ R).card := by
  have hit : ∀ e ∈ T \ inside T R, ∃ x ∈ e, x ∈ V \ R := by
    intro e h
    obtain ⟨he,no⟩ := mem_sdiff.mp h
    have a : ¬ e ⊆ R := fun s => no (mem_filter.mpr ⟨he,s⟩)
    obtain ⟨x,hx,out⟩ := not_subset.mp a
    exact ⟨x,hx,mem_sdiff.mpr ⟨(sim e he).1 hx,out⟩⟩
  have q := Construction.meetsBound (fun e h => (sim e (mem_sdiff.mp h).1).2) hit
  have b := (packedLower sim packed (S:=T \ inside T R) sdiff_subset).trans q
  omega

theorem matchingCap (sim : Simple V Z) (mask : E ⊆ Z) (v : Valid E R P) :
    (Fill.profile (saturate Z R P)).ν ≤ (V \ R).card + cost P := by
  let T := (maxPairs id (saturate Z R P)).choose
  have best : MaximalPairs id (saturate Z R P) T :=
    (maxPairs id (saturate Z R P)).choose_spec
  have st := best.1.trans (saturation mask v).2.1
  have ts : Simple V T := fun e he => sim e (st he)
  have cover : T ⊆ (T \ inside T R) ∪ internalEdges T P := by
    intro e he
    by_cases r : e ⊆ R
    · rcases mem_union.mp (best.1 he) with a | b
      · exact ((mem_sdiff.mp a).2 (mem_filter.mpr ⟨st he,r⟩)).elim
      obtain ⟨A,hA,i⟩ := mem_biUnion.mp b
      exact mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨he,(mem_filter.mp i).2⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,fun h => r (mem_filter.mp h).2⟩)
  have sum : (internalEdges T P).card ≤ cost P :=
    card_biUnion_le.trans (sum_le_sum fun A _ => insideBound ts best.2.1 A)
  exact (card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add (outsideBound ts best.2.1 R) sum))

/-- A partition reflecting a graph H is also valid for all its mandatory edges.
    Saturating it never decreases the number of edges. -/
theorem enlarge (low : E ⊆ H) (high : H ⊆ Z) (v : Valid H R P) :
    Valid E R P ∧ H ⊆ saturate Z R P :=
  ⟨⟨v.blocks,v.covers,v.unique,fun e h => v.keeps e (low h)⟩,(saturation high v).1⟩

end
end IntervalCertificates.Acoustic.Capacity.Cut
