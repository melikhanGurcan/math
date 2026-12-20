import IntervalCertificates.GroupCountQuota

/- Minimum lower endpoint for an interval preserving the local source
   counts when the total s is attained. Work with natural cardinalities. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H L T : Edges} {N s D F m : ℕ}

def seeds (N F : ℕ) (H : Edges) :=
  H.powerset.filter fun T => Packed id T ∧ T.card = required N F H

def seedCost (N D F : ℕ) (E H : Edges) : ℕ :=
  if h : (seeds N F H).Nonempty then
    (seeds N F H).inf' h fun T => quotaCost (N-F-D) (E ∪ T)
  else 0

def lowerSize (N s D F : ℕ) (E H : Edges) := max (s-D) (seedCost N D F E H)

theorem seedIff : T ∈ seeds N F H ↔ T ⊆ H ∧ Packed id T ∧ T.card = required N F H := by
  simp only [seeds,mem_filter,mem_powerset]

theorem seedsNonempty (sim : Simple V H) (N F : ℕ) : (seeds N F H).Nonempty := by
  obtain ⟨T,q⟩ := matchingOfSize sim
    (show required N F H ≤ rank H by rw [requiredMin]; exact min_le_left _ _)
  exact ⟨T,seedIff.mpr q⟩

theorem seedBound (h : T ∈ seeds N F H) (D : ℕ) (E : Edges) :
    seedCost N D F E H ≤ quotaCost (N-F-D) (E ∪ T) := by
  rw [seedCost,dif_pos (show (seeds N F H).Nonempty from ⟨T,h⟩)]
  exact inf'_le _ h

theorem seedOptimal (sim : Simple V H) (N D F : ℕ) (E : Edges) :
    ∃ T ∈ seeds N F H, seedCost N D F E H = quotaCost (N-F-D) (E ∪ T) := by
  have ne := seedsNonempty sim N F
  rw [seedCost,dif_pos ne]
  exact exists_mem_eq_inf' ne _

/-- Necessity uses a matching of size r extracted inside the lower graph. -/
theorem lowerSizeBound (sim : Simple V H) (low : E ⊆ L) (left : L ⊆ H)
    (hit : Fits N s D F (profile H) s) (same : Same N s D F L H) :
    lowerSize N s D F E H ≤ L.card := by
  obtain ⟨e,v,r⟩ := (lowerCounts left hit).mp same
  have simple : Simple V L := fun u h => sim u (left h)
  obtain ⟨T,sub,pack,sz⟩ := matchingOfSize simple r
  have h : T ∈ seeds N F H := seedIff.mpr ⟨sub.trans left,pack,sz⟩
  have bound := quotaNecessary sim (A:=E ∪ T) subset_union_right pack
    (show T.card = required N F H from sz) (union_subset low sub) left (Nat.sub_le _ D) v
  exact max_le e ((seedBound h D E).trans bound)

/-- Any minimizing seed extends to a witness at every size in the range. -/
theorem lowerWithSeed (sim : Simple V H) (low : E ⊆ H)
    (hit : Fits N s D F (profile H) s) (seed : T ∈ seeds N F H)
    (best : seedCost N D F E H = quotaCost (N-F-D) (E ∪ T))
    (lo : lowerSize N s D F E H ≤ m) (hi : m ≤ H.card) :
    ∃ L, E ∪ T ⊆ L ∧ L ⊆ H ∧ L.card = m ∧ Same N s D F L H := by
  obtain ⟨sub,pack,sz⟩ := seedIff.mp seed
  obtain ⟨e,c⟩ := max_le_iff.mp lo
  have enough := (Mask.hit.mp hit).2.2.2.1
  obtain ⟨L,l,b,v,q⟩ := (quotaIff sim subset_union_right pack sz
    (union_subset low sub) (Nat.sub_le _ D) enough).mpr ⟨best ▸ c,hi⟩
  refine ⟨L,l,b,q,(lowerCounts b hit).mpr ⟨e.trans q.ge,v,?_⟩⟩
  exact sz.ge.trans (upper (subset_union_right.trans l) pack)

theorem lowerSizeIff (sim : Simple V H) (low : E ⊆ H) (hit : Fits N s D F (profile H) s) :
    (∃ L, E ⊆ L ∧ L ⊆ H ∧ L.card = m ∧ Same N s D F L H) ↔
      lowerSize N s D F E H ≤ m ∧ m ≤ H.card := by
  constructor
  · rintro ⟨L,l,b,rfl,eq⟩
    exact ⟨lowerSizeBound sim l b hit eq,card_le_card b⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨T,seed,best⟩ := seedOptimal sim N D F E
    obtain ⟨L,l,b,c,eq⟩ := lowerWithSeed sim low hit seed best lo hi
    exact ⟨L,subset_union_left.trans l,b,c,eq⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
