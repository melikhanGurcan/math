import IntervalCertificates.Certificate

namespace IntervalCertificates.Acoustic
open Finset

/-- A pair of measured times can be moved by at most r each so that
    the second equals the first plus one prescribed displacement. -/
def Aligned (p q d r : ℝ) : Prop :=
  ∃ t : ℝ, p - r ≤ t ∧ t ≤ p + r ∧ q - r ≤ t + d ∧ t + d ≤ q + r

theorem alignedIff (p q d r : ℝ) :
    Aligned p q d r ↔ q-p-2*r ≤ d ∧ d ≤ q-p+2*r := by
  constructor
  · rintro ⟨t,a,b,c,e⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨(p+q-d)/2,by constructor <;> [linarith; constructor <;>
      [linarith; constructor <;> linarith]]⟩

/-- Independent bounded errors at each endpoint. One displacement
    works for *all* the observed pairs exactly at this spread threshold. -/
theorem commonShiftIff {I : Type} [Fintype I] [Nonempty I]
    (p q : I → ℝ) (r : ℝ) :
    (∃ d, ∀ i, Aligned (p i) (q i) d r) ↔
    ∀ i j, (q i - p i) - (q j - p j) ≤ 4*r := by
  constructor
  · rintro ⟨d,h⟩ i j
    have a := ((alignedIff _ _ _ _).mp (h i)).1
    have b := ((alignedIff _ _ _ _).mp (h j)).2
    linarith
  · intro h
    obtain ⟨m,_,hm⟩ := exists_max_image univ (fun i => q i - p i) univ_nonempty
    refine ⟨q m - p m - 2*r,fun i => (alignedIff _ _ _ _).mpr ?_⟩
    exact ⟨by have t : q i - p i ≤ q m - p m := hm i (mem_univ i);linarith,by linarith [h m i]⟩

end IntervalCertificates.Acoustic
