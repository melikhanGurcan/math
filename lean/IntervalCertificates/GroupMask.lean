import IntervalCertificates.GroupFill

/- Local obstructions in a labelled slot at a fixed final total. -/
namespace IntervalCertificates.Acoustic.Capacity.Mask
open Finset Isolated Fill Budget
noncomputable section

variable {A H U W : Edges} {N s D F q m : ℕ} {K : ℕ → Prop}

theorem packingSize (H : Edges) : 2 * (profile H).ν ≤ (verts H).card := by
  have mx := (maxPairs id H).choose_spec
  have le : ((maxPairs id H).choose.biUnion id).card ≤ (verts H).card :=
    card_le_card (biUnion_subset_biUnion_of_subset_left id mx.1)
  rw [show ((maxPairs id H).choose.biUnion id).card =
    2 * (maxPairs id H).choose.card from mx.2.1] at le
  exact le

/-- The interval predicate written as separate tests on edge count,
    incident labels and the maximum number of disjoint pairs. -/
theorem hit :
    Fits N s D F (profile H) q ↔
    (N-F+1)/2 ≤ q ∧ q ≤ s ∧ q-D ≤ H.card ∧
    N-F-D ≤ (verts H).card ∧ N-F-q ≤ (profile H).ν := by
  have le := packingSize H
  unfold Fits Admitted profile at *
  dsimp at le ⊢
  omega

/-- Forbidden counts that pass both cardinality tests at size m. -/
def Gap (N s D F : ℕ) (K : ℕ → Prop) (m q : ℕ) : Prop :=
  ¬K q ∧ (N-F+1)/2 ≤ q ∧ q ≤ s ∧ q-D ≤ m

theorem noGap (empty : ∀ p, ¬ Gap N s D F K H.card p) :
    Safe N s D F K H := by
  intro p fits
  by_contra no
  obtain ⟨l,r,t,_⟩ := hit.mp fits
  exact empty p ⟨no,l,r,t⟩

/-- Among the relevant forbidden counts it suffices to test the largest.
    All subtractions here and below are in the natural numbers. -/
theorem cutoff (gap : Gap N s D F K H.card q)
    (last : ∀ p, Gap N s D F K H.card p → p ≤ q) :
    Safe N s D F K H ↔
    (verts H).card < N-F-D ∨ (profile H).ν < N-F-q := by
  obtain ⟨no,l,r,t⟩ := gap
  constructor
  · intro safe
    by_contra bad
    exact no (safe q (hit.mpr ⟨l,r,t,by omega,by omega⟩))
  intro test p ok
  by_contra fail
  obtain ⟨a,b,c,d,e⟩ := hit.mp ok
  have := last p ⟨fail,a,b,c⟩
  omega

theorem lastGap :
    (∀ p, ¬ Gap N s D F K m p) ∨
    ∃ q, Gap N s D F K m q ∧ ∀ p, Gap N s D F K m p → p ≤ q := by
  classical
  by_cases someGap : ∃ p, Gap N s D F K m p
  · obtain ⟨p,h⟩ := someGap
    let T := (range (s+1)).filter (Gap N s D F K m)
    have member {r : ℕ} (u : Gap N s D F K m r) : r ∈ T :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u.2.2.1),u⟩
    obtain ⟨i,hi,top⟩ := exists_max_image T id ⟨p,member h⟩
    exact .inr ⟨i,(mem_filter.mp hi).2, fun _ e => top _ (member e)⟩
  exact .inl fun p e => someGap ⟨p,e⟩

/-- A concrete witness only needs the selected full pairs. Its remaining
    pulses are singletons. Validation needs no maximum matching. -/
def Witness (N s D F q : ℕ) (W : Edges) : Prop :=
  q ≤ s ∧ W.card ≤ q ∧ q ≤ W.card + D ∧ N-F ≤ (verts W).card + (q-W.card)

def Pairs (H : Edges) : Prop := ∀ e ∈ H, e.card ≤ 2

theorem realizes (two : Pairs W) (h : Witness N s D F q W) :
    Fits N s D F (profile W) q := by
  obtain ⟨limit,lo,hi,inc⟩ := h
  have small : ∀ i ∈ W, (id i).card ≤ 2 := two
  have room : (verts W).card ≤ 2 * W.card := twoSlots id W small
  obtain ⟨T,sub,pack,bound⟩ := extractPacking id W small
  have mm : T.card ≤ (profile W).ν := (maxPairs id W).choose_spec.2.2 T sub pack
  change (verts W).card ≤ W.card + T.card at bound
  apply hit.mpr
  omega

theorem compact (two : Pairs H) :
    Fits N s D F (profile H) q ↔ ∃ W ⊆ H, Witness N s D F q W := by
  constructor
  · intro h
    have small : ∀ i ∈ H, (id i).card ≤ 2 := two
    obtain ⟨W,sub,r,eq,limit,loss,inc⟩ :=
      realizePairs id H _ (maxPairs id H).choose_spec small
        (N:=N) (M:=s) (D:=D) (F:=F) (q:=q) h
    change N-F ≤ (verts W).card+r at inc
    exact ⟨W,sub,limit,by omega,by omega,by omega⟩
  rintro ⟨W,sub,h⟩
  exact retain sub le_rfl (realizes (fun i hi => two i (sub hi)) h)

theorem conflict (two : Pairs H) (bad : ¬ Safe N s D F K H) :
    ∃ q W, W ⊆ H ∧ ¬K q ∧ Witness N s D F q W ∧ W.card ≤ s ∧
      ¬ Safe N s D F K W := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨q,h,no⟩ := bad
  obtain ⟨W,sub,w⟩ := (compact two).mp h
  exact ⟨q,W,sub,no,w,w.2.1.trans w.1,
    fun ok => no (ok q (realizes (fun i hi => two i (sub hi)) w))⟩

/-- Every acceptable completion omits at least one optional edge of W. -/
theorem missing (bad : ¬ Safe N s D F K W) (keep : A ⊆ H)
    (ok : Safe N s D F K H) : ∃ e ∈ W \ A, e ∉ H := by
  have n : ¬ W ⊆ H := fun sub => bad (down sub le_rfl ok)
  obtain ⟨e,he,absent⟩ := not_subset.mp n
  exact ⟨e,mem_sdiff.mpr ⟨he,fun h => absent (keep h)⟩,absent⟩

/-- A family of conflicting edge sets. They may overlap on installed edges. -/
structure Bundle (N s D F : ℕ) (K : ℕ → Prop) (A U : Edges)
    (C : Finset Edges) : Prop where
  sub : ∀ W ∈ C, W ⊆ U
  bad : ∀ W ∈ C, ¬ Safe N s D F K W
  apart : ∀ W ∈ C, ∀ V ∈ C, ∀ e ∈ W \ A, e ∈ V \ A → W = V

variable {C : Finset Edges}

/-- Distinct conflicts force distinct deletions. No disjointness of the
    incident labels is required. -/
theorem packing (b : Bundle N s D F K A U C) (keep : A ⊆ H)
    (sub : H ⊆ U) (ok : Safe N s D F K H) : H.card + C.card ≤ U.card := by
  have chooseEdge (W : Edges) : ∃ e, W ∈ C → e ∈ W \ A ∧ e ∉ H := by
    by_cases h : W ∈ C
    · obtain ⟨e,i,x⟩ := missing (b.bad W h) keep ok
      exact ⟨e,fun _ => ⟨i,x⟩⟩
    exact ⟨∅,fun i => False.elim (h i)⟩
  choose f hf using chooseEdge
  have cnt : C.card ≤ (U \ H).card := by
    apply card_le_card_of_injOn f
    · intro W h
      exact mem_sdiff.mpr ⟨b.sub W h (mem_sdiff.mp (hf W h).1).1,(hf W h).2⟩
    intro W h V i eq
    exact b.apart W h V i (f W) (hf W h).1 (eq.symm ▸ (hf V i).1)
  rw [card_sdiff_of_subset sub] at cnt
  have := card_le_card sub
  omega

end
end IntervalCertificates.Acoustic.Capacity.Mask
