import IntervalCertificates.BoxCountPatterns

/-! Count distinct supports of all attaining real multipliers, preserving
all original row labels and the two groups of side labels. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ}

/-- Direct definition in terms of the original 26 by 6 system. -/
def family (r d a b l h : ℝ) : Finset Labels :=
  univ.filter (fun L => ∃ u p q, attains r d a b l h u p q ∧ support u p q = L)

theorem familyImage (hd : Domain r d a b l h) :
    family r d a b l h = (choices r d a b l h).image labels := by
  ext L
  simp only [family,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨u,p,q,hu,rfl⟩
    obtain ⟨ok,x,y,z⟩ := toPoint hd hu
    refine ⟨_,choosePositive ok,?_⟩
    rw [← readSupport ok.toMixture,x,y,z]
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨v,hv,rfl⟩ := realize hs
    exact ⟨_,_,_,fromPoint hv,readSupport hv.toMixture⟩

/-- Nonempty sets of maximizing pieces and arbitrary zero-cost pairs
classify distinct supports without overcounting. -/
theorem supportCount (hd : Domain r d a b l h) :
    (family r d a b l h).card =
      (2^(active r d h).card - 1) * 2^(free r d a b l h).card := by
  have inj : Set.InjOn labels ↑(choices r d a b l h) := by
    intro x hx y hy e
    exact (decodeLabels x (separation hd hx)).symm.trans
      ((congrArg decode e).trans (decodeLabels y (separation hd hy)))
  rw [familyImage hd,card_image_of_injOn inj,choices,card_product,
      card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,card_powerset]

theorem activeBounds (hd : Domain r d a b l h) :
    1 ≤ (active r d h).card ∧ (active r d h).card ≤ 3 := by
  refine ⟨card_pos.mpr ?_,(card_le_univ _).trans_eq (Fintype.card_fin 3)⟩
  obtain ⟨u,p,q,m⟩ :=
    shiftedDual r d a b l h
  obtain ⟨ok,_⟩ := toPoint hd (show attains r d a b l h u p q from m)
  obtain ⟨n,t,_⟩ := memChoices.mp (choosePositive ok)
  exact (nonempty_iff_ne_empty.mpr n).mono t

theorem tripleIff :
    (active r d h).card = 3 ↔ d = 12*r ∧ h = 2*r := by
  have full := card_eq_iff_eq_univ (active r d h)
  rw [Fintype.card_fin] at full
  rw [full]
  constructor
  · intro e
    have j (i : Fin 3) : i ∈ active r d h := by rw [e]; exact mem_univ _
    have u : excess r d h = d/3 := (mem_filter.mp (j 0)).2
    have v : excess r d h = (3*d-3*h-2*r)/7 := (mem_filter.mp (j 1)).2
    have w : excess r d h = (3*d-8*r)/7 := (mem_filter.mp (j 2)).2
    constructor <;> linarith only [u,v,w]
  · rintro ⟨d₀,h₀⟩
    have v : (3*d-3*h-2*r)/7 = d/3 := by linarith
    have w : (3*d-8*r)/7 = d/3 := by linarith
    have m : excess r d h = d/3 := by rw [excess,v,w,max_self,max_self]
    apply eq_univ_of_forall
    intro i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    fin_cases i
    · exact m
    · exact m.trans v.symm
    · exact m.trans w.symm

theorem threePairs (hl : 0 ≤ l) (hh : 0 < h) :
    free r d a b l h ⊆ {0,1,2} := by
  intro i hi
  fin_cases i
  · decide
  · decide
  · decide
  · have e : h+l = 0 := (mem_filter.mp hi).2
    linarith

theorem freeBounds (hd : Domain r d a b l h) :
    (free r d a b l h).card ≤ 4 ∧
    ((active r d h).card = 3 → (free r d a b l h).card ≤ 3) := by
  refine ⟨(card_le_univ _).trans_eq (Fintype.card_fin 4),?_⟩
  intro eq
  have h₀ := (tripleIff.mp eq).2
  have e : 0 < h := by linarith only [hd.lo,h₀]
  exact (card_le_card (threePairs hd.hl e)).trans_eq (by decide)

/-- Small finite spectrum, with consecutive top values 48 and 56. -/
theorem classification (hd : Domain r d a b l h) :
    (family r d a b l h).card ∈
      ({1,2,3,4,6,7,8,12,14,16,24,28,48,56} : Finset ℕ) ∧
    ((family r d a b l h).card = 56 ↔
      (active r d h).card = 3 ∧ (free r d a b l h).card = 3) ∧
    ((family r d a b l h).card = 48 ↔
      (active r d h).card = 2 ∧ (free r d a b l h).card = 4) := by
  rw [supportCount hd]
  obtain ⟨k₀,k₁⟩ := activeBounds hd
  obtain ⟨m₁,m₂⟩ := freeBounds hd
  generalize (active r d h).card = k at *
  generalize (free r d a b l h).card = m at *
  have e : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have f : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases e with rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl|rfl <;>
    first | decide | omega

theorem supportBound (hd : Domain r d a b l h) :
    (family r d a b l h).card ≤ 56 := by
  have e := (classification hd).1
  simp only [mem_insert,mem_singleton] at e
  omega

end
end IntervalCertificates.Axis.DelayBox.Count
