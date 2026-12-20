import IntervalCertificates.GroupCutMatching

/- The label profile is unconditional. For the converse direction of the
   matching profile, the existence part of the Tutte–Berge formula is an
   explicit hypothesis. Bounds are strict to account for the empty state. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section
open scoped Classical

variable {V R : Finset ℕ} {E Z H P : Edges} {N D F q m t b : ℕ}

def labelCap (V : Finset ℕ) (E Z : Edges) (t : ℕ) :=
  (V.powerset.filter fun R => R.card < t ∧ E ⊆ inside Z R).sup
    fun R => (inside Z R).card + 1

def separatorCap (V : Finset ℕ) (E Z : Edges) (b : ℕ) :=
  V.powerset.sup fun R =>
    ((range b).filter fun h => (V \ R).card + h < b).sup fun h =>
      advance (Z.card - (inside Z R).card) (table E Z R.card R h)

/-- A graph admits a separator and a respecting partition at its own matching
    number. In the written proof these blocks are the remaining components. -/
def Barrier (V : Finset ℕ) (H : Edges) :=
  ∃ R ⊆ V, ∃ P, Valid H R P ∧ (V \ R).card + cost P ≤ (Fill.profile H).ν

def Barriers (V : Finset ℕ) (E Z : Edges) :=
  ∀ H, E ⊆ H → H ⊆ Z → Barrier V H

theorem labelIff (sim : Simple V Z) :
    m < labelCap V E Z t ↔
    ∃ H, H ⊆ Z ∧ E ⊆ H ∧ (verts H).card < t ∧ m ≤ H.card := by
  rw [labelCap,Finset.lt_sup_iff]
  constructor
  · rintro ⟨R,r,w⟩
    obtain ⟨_,size,mask⟩ := mem_filter.mp r
    have sub : verts (inside Z R) ⊆ R := by
      intro x hx
      obtain ⟨e,a,p⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp a).2 p
    exact ⟨inside Z R,filter_subset _ _,mask,lt_of_le_of_lt (card_le_card sub) size,by omega⟩
  · rintro ⟨H,sub,mask,a,b⟩
    have small : verts H ⊆ V := by
      intro x hx
      obtain ⟨e,r,p⟩ := mem_biUnion.mp hx
      exact (sim _ (sub r)).1 p
    have keep : H ⊆ inside Z (verts H) := by
      intro e he
      exact mem_filter.mpr ⟨sub he,fun _ u => mem_biUnion.mpr ⟨e,he,u⟩⟩
    exact ⟨verts H,mem_filter.mpr ⟨mem_powerset.mpr small,a,mask.trans keep⟩,
      Nat.lt_succ_of_le (b.trans (card_le_card keep))⟩

theorem separatorIff (mask : E ⊆ Z) (proper : Proper Z) :
    m < separatorCap V E Z b ↔
    ∃ R ⊆ V, ∃ P, Valid E R P ∧ (V \ R).card + cost P < b ∧
      m ≤ (saturate Z R P).card := by
  rw [separatorCap,Finset.lt_sup_iff]
  constructor
  · rintro ⟨R,r,w⟩
    obtain ⟨h,y,z⟩ := Finset.lt_sup_iff.mp w
    obtain ⟨P,v,c,k⟩ := (tableIff mask proper le_rfl).mp ((advanceIff _ _ _).mp z)
    have charge : (V \ R).card + h < b := (mem_filter.mp y).2
    refine ⟨R,mem_powerset.mp r,P,v,by omega,?_⟩
    rw [(saturation mask v).2.2]
    omega
  · rintro ⟨R,r,P,v,c,size⟩
    have eq := (saturation mask v).2.2
    refine ⟨R,mem_powerset.mpr r,Finset.lt_sup_iff.mpr
      ⟨cost P,mem_filter.mpr ⟨mem_range.mpr (by omega),c⟩,(advanceIff _ _ _).mpr ?_⟩⟩
    exact (tableIff mask proper le_rfl).mpr ⟨P,v,rfl,by omega⟩

theorem soundCap (sim : Simple V Z) (mask : E ⊆ Z)
    (big : m < separatorCap V E Z b) :
    ∃ H, H ⊆ Z ∧ E ⊆ H ∧ (Fill.profile H).ν < b ∧ m ≤ H.card := by
  obtain ⟨R,_,P,v,c,h⟩ := (separatorIff mask (nonemptyEdges sim)).mp big
  obtain ⟨low,high,_⟩ := saturation mask v
  exact ⟨saturate Z R P,high,low,lt_of_le_of_lt (matchingCap sim mask v) c,h⟩

theorem dominates (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z)
    (barrier : Barrier V H) (cap : (Fill.profile H).ν < b) :
    H.card < separatorCap V E Z b := by
  obtain ⟨R,r,P,v,c⟩ := barrier
  obtain ⟨w,a⟩ := enlarge low high v
  exact (separatorIff (low.trans high) (nonemptyEdges sim)).mpr
    ⟨R,r,P,w,lt_of_le_of_lt c cap,card_le_card a⟩

theorem matchingIff (sim : Simple V Z) (mask : E ⊆ Z) (tb : Barriers V E Z) :
    m < separatorCap V E Z b ↔
    ∃ H, H ⊆ Z ∧ E ⊆ H ∧ (Fill.profile H).ν < b ∧ m ≤ H.card := by
  refine ⟨soundCap sim mask,?_⟩
  rintro ⟨H,high,low,c,size⟩
  exact lt_of_le_of_lt size (dominates sim low high (tb _ low high) c)

theorem widthEq (sim : Simple V Z) (mask : E ⊆ Z) (tb : Barriers V E Z) :
    Cross.width N D F E Z q =
      max (labelCap V E Z (N-F-D)) (separatorCap V E Z (N-F-q)) := by
  have both (r : ℕ) : r < Cross.width N D F E Z q ↔
      r < max (labelCap V E Z (N-F-D)) (separatorCap V E Z (N-F-q)) := by
    rw [Cross.widthIff,lt_max_iff,labelIff sim,matchingIff sim mask tb]
    constructor
    · rintro ⟨H,u,a,l|w,g⟩
      · exact Or.inl ⟨H,u,a,l,g⟩
      · exact Or.inr ⟨H,u,a,w,g⟩
    · rintro (⟨H,u,a,l,g⟩ | ⟨H,u,a,w,g⟩)
      · exact ⟨H,u,a,Or.inl l,g⟩
      · exact ⟨H,u,a,Or.inr w,g⟩
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((both _).mp h))
    (le_of_not_gt fun h => (lt_irrefl _) ((both _).mpr h))

theorem exactSize {s : ℕ} {K : ℕ → Prop} (sim : Simple V Z) (mask : E ⊆ Z)
    (tb : Barriers V E Z) (lo : E.card ≤ m) (hi : m ≤ Z.card) :
    (∃ H, E ⊆ H ∧ H ⊆ Z ∧ H.card = m ∧ Fill.Safe N s D F K H) ↔
    ∀ q ∈ Cross.holes N s D F K Z,
      m < max (q-D) (max (labelCap V E Z (N-F-D)) (separatorCap V E Z (N-F-q))) := by
  rw [Cross.sizeIff mask lo hi]
  simp only [Cross.limit,widthEq sim mask tb]

end
end IntervalCertificates.Acoustic.Capacity.Cut
