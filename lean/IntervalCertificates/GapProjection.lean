import IntervalCertificates.GapSupports

/-! Count actual supports and project them onto their active extra rows.
The support result transfers to an entire set of real slope vectors. -/
namespace IntervalCertificates.Pentagons.Gap
noncomputable section
open Finset

/-- Distinct sets of active rows, for either notion of feasibility. -/
def family {m : ℕ} (P : Weights m → Prop) : Finset (Finset (Row m)) := by
  classical
  exact univ.filter (fun s => ∃ u, P u ∧ rows u = s)

theorem memFamily {m : ℕ} {P : Weights m → Prop} {s : Finset (Row m)} :
    s ∈ family P ↔ ∃ u, P u ∧ rows u = s := by
  classical
  simp [family]

def extras {m : ℕ} (S : Finset (Row m)) : Finset (Fin m) :=
  univ.filter (fun i => E i ∈ S)

/-- Number of positive extra-row coordinates, over all admitted supports. -/
def counts {m : ℕ} (P : Weights m → Prop) : Finset ℕ :=
  (family P).image fun S => (extras S).card

variable {t : Fin 7 → ℝ}

theorem allFamilies (h : SameSupports slopes t) :
    family (NormalAt t) = (univ.erase ∅).image encode := by
  ext S
  rw [memFamily,← h S,normalSupportIff]
  simp [Finset.nonempty_iff_ne_empty]

theorem minimalFamilies (h : SameSupports slopes t) :
    family (IrredAt t) = univ.image (fun i => encode {i}) := by
  ext S
  rw [memFamily,← (minimalSupportsIff.mpr h) S,minimalSupportIff]
  simp

theorem familySizes (h : SameSupports slopes t) :
    (family (NormalAt t)).card = 7 ∧ (family (IrredAt t)).card = 3 := by
  rw [allFamilies h,minimalFamilies h,card_image_of_injective _ encodeInjective,
    card_image_of_injective _ (show Function.Injective (fun i => encode {i}) from by
      intro i j e; simpa using encodeInjective e)]
  simp [card_erase_of_mem]

theorem extraPattern (s : Finset (Fin 3)) (hs : s.Nonempty) :
    extras (encode s) = if 0 ∈ s ∨ 1 ∈ s then {2,3,6} else {6} := by
  have someLabel : 0 ∈ s ∨ 1 ∈ s ∨ 2 ∈ s := by
    obtain ⟨i,hi⟩ := hs
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  split
  case isTrue h =>
    ext i
    fin_cases i <;> norm_num [extras,encode,E,owners,Sum.elim,h,someLabel] <;> decide
  case isFalse h =>
    ext i
    fin_cases i <;> norm_num [extras,encode,E,owners,Sum.elim,h,someLabel] <;> decide

theorem gap (h : SameSupports slopes t) :
    counts (NormalAt t) = {1,3} ∧ counts (IrredAt t) = {1,3} := by
  have one : (extras (encode {2})).card = 1 := by
    rw [extraPattern _ (singleton_nonempty _)]
    decide
  have three : (extras (encode {0})).card = 3 := by
    rw [extraPattern _ (singleton_nonempty _)]
    decide
  have small : ({1,3} : Finset ℕ) ⊆ counts (IrredAt t) := by
    intro n hn
    rw [counts,minimalFamilies h]
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact mem_image.mpr ⟨_,mem_image.mpr ⟨2,mem_univ _,rfl⟩,one⟩
    · exact mem_image.mpr ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩,three⟩
  have inc : counts (IrredAt t) ⊆ counts (NormalAt t) := by
    apply image_mono
    intro S hS
    obtain ⟨u,hu,e⟩ := memFamily.mp hS
    exact memFamily.mpr ⟨u,hu.1,e⟩
  have large : counts (NormalAt t) ⊆ {1,3} := by
    intro n hn
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
    obtain ⟨s,hs,rfl⟩ := (normalSupportIff S).mp ((h S).mpr (memFamily.mp hS))
    rw [extraPattern s hs]
    split <;> decide
  exact ⟨Subset.antisymm large (small.trans inc),Subset.antisymm (inc.trans large) small⟩

theorem allAndMinimal (h : SamePartition slopes t) :
    (family (NormalAt t)).card = 7 ∧ (family (IrredAt t)).card = 3 ∧
    counts (NormalAt t) = {1,3} ∧ counts (IrredAt t) = {1,3} := by
  have e := cellSuffices h
  exact ⟨(familySizes e).1,(familySizes e).2,gap e⟩

theorem exactExample :
    (family (NormalAt slopes)).card = 7 ∧ (family (IrredAt slopes)).card = 3 ∧
    counts (NormalAt slopes) = {1,3} ∧ counts (IrredAt slopes) = {1,3} :=
  allAndMinimal (fun _ => cellRefl _ _)

end
end IntervalCertificates.Pentagons.Gap
