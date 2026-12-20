import IntervalCertificates.GroupFamily

/- Each edge either meets a cover C or lies in the extra clique T.
Thus every matching has at most |C| + floor(|T|/2) edges. The
estimate does not require the ambient graph to be extremal. -/
namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
noncomputable section

variable {n t k Q e : ℕ} {A U : Finset (Finset ℕ)} {C T : Finset ℕ}

def Allowed (C T B : Finset ℕ) : Prop :=
  B ⊆ T ∨ ∃ x ∈ B, x ∈ C

theorem meetsBound (size : ∀ B ∈ U, B.card = 2)
    (cross : ∀ B ∈ U, ∃ x ∈ B, x ∈ C) :
    (U.biUnion id).card ≤ C.card + U.card := by
  have one (B : Finset ℕ) (m : B ∈ U) : (B \ C).card ≤ 1 := by
    obtain ⟨x,a,b⟩ := cross B m
    have z : B \ C ⊂ B :=
      ⟨fun _ i => (mem_sdiff.mp i).1,fun sub => (mem_sdiff.mp (sub a)).2 b⟩
    have h := card_lt_card z
    rw [size B m] at h
    omega
  have sub : U.biUnion id ⊆ C ∪ U.biUnion (fun B => B \ C) := by
    intro x m
    obtain ⟨B,h,u⟩ := mem_biUnion.mp m
    by_cases z : x ∈ C
    · exact mem_union_left _ z
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,h,mem_sdiff.mpr ⟨u,z⟩⟩)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum one).trans (by simp))

theorem matchingBound (size : ∀ B ∈ U, B.card = 2)
    (split : ∀ B ∈ U, Allowed C T B) (p : Packed id U) :
    U.card ≤ C.card + T.card/2 := by
  let R := U.filter fun B => B ⊆ T
  let S := U \ R
  have rs : R ⊆ U := filter_subset _ _
  have ct : S.card = U.card - R.card := card_sdiff_of_subset rs
  have rt : R.biUnion id ⊆ T := by
    intro x m
    obtain ⟨B,h,u⟩ := mem_biUnion.mp m
    exact (mem_filter.mp h).2 u
  have sb := meetsBound (U:=S) (C:=C)
    (fun B h => size B (mem_sdiff.mp h).1) (by
      intro B h
      obtain ⟨m,no⟩ := mem_sdiff.mp h
      exact (split B m).resolve_left fun b => no (mem_filter.mpr ⟨m,b⟩))
  have rb := twoSlots id R fun B h => (size B (rs h)).le
  have sub : U.biUnion id ⊆ S.biUnion id ∪ R.biUnion id := by
    intro x m
    obtain ⟨B,h,u⟩ := mem_biUnion.mp m
    by_cases r : B ∈ R
    · exact mem_union_right _ (mem_biUnion.mpr ⟨B,r,u⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨h,r⟩,u⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  have v := card_le_card rt
  have r := card_le_card rs
  unfold Packed at p
  omega

end
end IntervalCertificates.Acoustic.Capacity.Construction
