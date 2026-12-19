import IntervalCertificates.ShiftConsensus

namespace IntervalCertificates.Acoustic.Consensus
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]

def worstLeft (p q : I → J → ℝ) (r : ℝ) (i : I) :=
  univ.sup' univ_nonempty (fun j => q i j - p i j - 2*r)

def worstRight (p q : I → J → ℝ) (r : ℝ) (i : I) :=
  univ.inf' univ_nonempty (fun j => q i j - p i j + 2*r)

/-- The adjustment within each pair may vary, but the receiver
    displacement and the retained indices are shared by every test. -/
theorem robustHit (p q : I → J → ℝ) (r d : ℝ) (i : I) :
    i ∈ Hits (worstLeft p q r) (worstRight p q r) d ↔
      ∀ j, Aligned (p i j) (q i j) d r := by
  rw [hitIff,worstLeft,worstRight,sup'_le_iff,le_inf'_iff]
  simp only [mem_univ,true_implies,alignedIff,forall_and]

theorem fixedChoice (p q : I → J → ℝ) (M : Finset I) (b : ℕ)
    (pos : 0 < b) (r : ℝ) :
    (∃ S : Finset I, M ⊆ S ∧ b ≤ S.card ∧
        ∃ d, ∀ i ∈ S, ∀ j, Aligned (p i j) (q i j) d r) ↔
      ∃ i, M ⊆ Hits (worstLeft p q r) (worstRight p q r) (worstLeft p q r i) ∧
        b ≤ (Hits (worstLeft p q r) (worstRight p q r) (worstLeft p q r i)).card := by
  rw [← requiredScan _ _ _ _ pos]
  constructor
  · rintro ⟨S,m,c,d,h⟩
    have sub : S ⊆ Hits (worstLeft p q r) (worstRight p q r) d :=
      fun i hi => (robustHit ..).mpr (h i hi)
    exact ⟨d,m.trans sub,c.trans (card_le_card sub)⟩
  · rintro ⟨d,m,c⟩
    exact ⟨_,m,c,d,fun _ h => (robustHit ..).mp h⟩

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem changeOfLags (p q p' q' : I → ℝ) (M : Finset I) (b : ℕ)
    (r δ : ℝ) (h : ∀ i, |(q' i - p' i) - (q i - p i)| ≤ δ)
    (fit : Fit p q M b r) : Fit p' q' M b (r+δ/2) := by
  obtain ⟨S,m,c,d,f⟩ := fit
  refine ⟨S,m,c,d,fun i hi => (alignedIff ..).mpr ?_⟩
  have a := abs_le.mp (h i)
  have z := (alignedIff ..).mp (f i hi)
  constructor <;> linarith

/-- Even a single required label can need a positive radius if the
    displacement is fixed before the test is selected. -/
theorem adaptationGap (r : ℝ) :
    (∀ x : ℝ, ∃ d, Aligned 0 x d 0) ∧
    (∀ d, Aligned 0 0 d r → Aligned 0 4 d r → 1 ≤ r) ∧
    Aligned 0 0 2 1 ∧ Aligned 0 4 2 1 := by
  simp only [alignedIff]
  refine ⟨fun x => ⟨x,by simp⟩,fun d a b => ?_,by norm_num,by norm_num⟩
  linarith

end
end IntervalCertificates.Acoustic.Consensus
