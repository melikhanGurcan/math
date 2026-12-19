import IntervalCertificates.PhaseExtremum

namespace IntervalCertificates.Acoustic.Phase
open Finset
noncomputable section

variable {I : Type} (Q : ℝ → ℤ) (p q : I → ℝ)

def lag (s t : ℝ) (i : I) : ℝ := Q (q i + t) - (Q (p i + s) : ℝ)

def cost (i j : I) : ℝ :=
  (Q (1/2 + (q i - q j)) : ℝ) + Q (1/2 + (p j - p i))

def Works (S : Finset I) (s t r : ℝ) :=
  ∃ d, ∀ i ∈ S, Aligned 0 (lag Q p q s t i) d r

theorem worksIff (S : Finset I) (s t r : ℝ) :
    Works Q p q S s t r ↔ ∀ i ∈ S, ∀ j ∈ S,
    lag Q p q s t i - lag Q p q s t j ≤ 4*r := by
  constructor
  · rintro ⟨d,h⟩ i hi j hj
    have a := ((alignedIff ..).mp (h i hi)).1
    have b := ((alignedIff ..).mp (h j hj)).2
    linarith
  · intro h
    by_cases hk : S.Nonempty
    · obtain ⟨i,hi,up⟩ := exists_max_image S (lag Q p q s t) hk
      refine ⟨lag Q p q s t i-2*r, fun j hj => (alignedIff ..).mpr ?_⟩
      constructor <;> linarith [up j hj, h i hi j hj]
    · exact ⟨0, fun i hi => (hk ⟨i,hi⟩).elim⟩

variable {Q} (hq : Nearest Q)
include hq

theorem dominates (i j : I) (s t : ℝ) :
    lag Q p q s t i - lag Q p q s t j ≤ cost Q p q i j := by
  have a := increment hq (q j + t) (q i - q j)
  have b := increment hq (p i + s) (p j - p i)
  rw [show q j + t + (q i - q j) = q i + t by ring] at a
  rw [show p i + s + (p j - p i) = p j + s by ring] at b
  unfold cost lag
  have h : (Q (q i + t) : ℝ) - Q (q j + t) ≤ Q (1/2 + (q i - q j)) := by exact_mod_cast a
  have g : (Q (p j + s) : ℝ) - Q (p i + s) ≤ Q (1/2 + (p j - p i)) := by exact_mod_cast b
  linarith

theorem attained (i j : I) :
    let s := 1/2 - p i
    let t := 1/2 - q j
    lag Q p q s t i - lag Q p q s t j = cost Q p q i j := by
  dsimp [lag,cost]
  rw [show p i + (1/2 - p i) = 1/2 by ring,
      show q j + (1/2 - q j) = 1/2 by ring,half hq,
      show q i + (1/2 - q j) = 1/2 + (q i - q j) by ring,
      show p j + (1/2 - p i) = 1/2 + (p j - p i) by ring]
  push_cast
  ring

/-- A single retained set must work for every pair of clock offsets.
    The fitting displacement may depend on the offsets. -/
theorem robust (S : Finset I) (r : ℝ) :
    (∀ s t, Works Q p q S s t r) ↔
    ∀ i ∈ S, ∀ j ∈ S, cost Q p q i j ≤ 4*r := by
  constructor
  · intro h i hi j hj
    rw [← attained p q hq i j]
    exact (worksIff ..).mp (h _ _) i hi j hj
  · intro h s t
    exact (worksIff ..).mpr fun i hi j hj =>
      (dominates p q hq i j s t).trans (h i hi j hj)

theorem sampled (S : Finset I) (r : ℝ) :
    (∀ s t, Works Q p q S s t r) ↔
    ∀ i ∈ S, ∀ j ∈ S, Works Q p q S (1/2-p i) (1/2-q j) r := by
  refine ⟨fun h _ _ _ _ => h _ _, fun h => (robust p q hq S r).mpr ?_⟩
  intro i hi j hj
  rw [← attained p q hq i j]
  exact (worksIff ..).mp (h i hi j hj) i hi j hj

theorem quota (M : Finset I) (b : ℕ) (r : ℝ) :
    (∃ S : Finset I, M ⊆ S ∧ b ≤ S.card ∧ ∀ s t, Works Q p q S s t r) ↔
    ∃ S : Finset I, M ⊆ S ∧ b ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S,
      cost Q p q i j ≤ 4*r := by
  simp only [robust p q hq]

end
end IntervalCertificates.Acoustic.Phase
