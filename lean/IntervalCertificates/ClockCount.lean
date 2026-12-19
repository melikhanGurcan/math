import IntervalCertificates.ClockChoices

/- The effective number of pieces is the old number with the optional
piece, when active, replaced by one copy per clock path. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

def exponent (n : ℕ) (A : Finset (Fin 3)) : ℕ :=
  if 0 ∈ A then n + (A.card - 1) else A.card

theorem count (n : ℕ) (hd : Domain r d a b l h) :
    (lifted n r d a b l h).card =
      (2 ^ exponent n (active r d h) - 1) * 2 ^ (free r d a b l h).card := by
  let back (P : Code n) := index (decode P.1) P.2
  have e (v : Index n) (hv : v ∈ indices n r d a b l h) : back (encode v) = v := by
    obtain ⟨w,_,t⟩ := choiceOfIndex v hv
    dsimp only [back,encode]
    rw [decodeLabels _ (separation hd w),t]
  have inj : Set.InjOn (@encode n) ↑(indices n r d a b l h) := by
    intro x hx y hy h
    exact (e x hx).symm.trans ((congrArg back h).trans (e y hy))
  have z : (∅,∅) ∈ ((active r d h).erase 0).powerset ×ˢ
      (available n (active r d h)).powerset :=
    mem_product.mpr ⟨mem_powerset.mpr (empty_subset _),mem_powerset.mpr (empty_subset _)⟩
  rw [liftedImage _ hd,card_image_of_injOn inj,indices,card_product,card_erase_of_mem z,
    card_product,card_powerset,card_powerset,card_powerset,← pow_add]
  by_cases u : 0 ∈ active r d h
  · rw [card_erase_of_mem u,available,if_pos u,card_univ,Fintype.card_fin,
      exponent,if_pos u,Nat.add_comm _ n]
  · rw [erase_eq_of_notMem u,available,if_neg u,card_empty,Nat.add_zero,exponent,if_neg u]

/-- The two rows remaining after excluding piece A include piece C
    if they are both active. Then the fourth cancellation is forbidden. -/
theorem pairWithoutA (hd : Domain r d a b l h) (no : 0 ∉ active r d h)
    (two : (active r d h).card = 2) : (free r d a b l h).card ≤ 3 := by
  have sub : active r d h ⊆ {1,2} := by
    intro i hi
    fin_cases i
    · exact (no hi).elim
    · decide
    · decide
  have all := eq_of_subset_of_card_le sub (by rw [two]; decide)
  have g : 2 ∈ active r d h := by rw [all]; decide
  have v : (3*d-3*h-2*r)/7 ≤ excess r d h :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have w : excess r d h = (3*d-8*r)/7 := (mem_filter.mp g).2
  have p : 0 < h := by linarith only [v,w,hd.lo]
  exact (card_le_card (threePairs hd.hl p)).trans_eq (by decide)

def profiles (n : ℕ) : Finset (ℕ × ℕ) :=
  ({1} ×ˢ range 5) ∪ ({2} ×ˢ range 4) ∪ ({n} ×ˢ range 5) ∪
    ({n+1} ×ˢ range 5) ∪ ({n+2} ×ˢ range 4)

theorem profile (n : ℕ) (hd : Domain r d a b l h) :
    (exponent n (active r d h),(free r d a b l h).card) ∈ profiles n := by
  have k := activeBounds hd
  have m := freeBounds hd
  simp only [profiles,mem_union,mem_product,mem_singleton,mem_range,exponent]
  by_cases u : 0 ∈ active r d h
  · rw [if_pos u]
    omega
  rw [if_neg u]
  have w := pairWithoutA hd u
  have p : (active r d h).card ≠ 3 := by
    intro t
    have f := card_eq_iff_eq_univ (active r d h)
    rw [Fintype.card_fin] at f
    exact u (by rw [f.mp t]; exact mem_univ _)
  omega

def value (v : ℕ × ℕ) : ℕ := (2^v.1 - 1) * 2^v.2

theorem attainedProfile (n : ℕ) (hd : Domain r d a b l h) :
    (lifted n r d a b l h).card ∈ (profiles n).image value :=
  mem_image.mpr ⟨_,profile n hd,(count n hd).symm⟩

end
end IntervalCertificates.Axis.DelayBox.Count.Clock
