import IntervalCertificates.PhaseCriterion

namespace IntervalCertificates.Acoustic.Phase
noncomputable section
open Finset

variable {I : Type} {Q : ℝ → ℤ} (h : Nearest Q)
include h

theorem sandwich (p q : I → ℝ) (i j : I) :
    let x := q i - p i - (q j - p j)
    x ≤ cost Q p q i j ∧ cost Q p q i j ≤ x + 2 := by
  dsimp only [cost]
  have a := abs_le.mp (h.err (1/2 + (q i - q j)))
  have b := abs_le.mp (h.err (1/2 + (p j - p i)))
  constructor <;> linarith

theorem original (p q : I → ℝ) (S : Finset I) (r : ℝ)
    (all : ∀ s t, Works Q p q S s t r) :
    ∃ d, ∀ i ∈ S, Aligned (p i) (q i) d r := by
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,m⟩ := exists_max_image S (fun k => q k-p k) hs
    refine ⟨q i - p i - 2*r, fun j hj => (alignedIff ..).mpr ?_⟩
    have a := ((sandwich h p q i j).1).trans ((robust p q h S r).mp all i hi j hj)
    have b : q j - p j ≤ q i - p i := m j hj
    constructor <;> linarith
  · exact ⟨0, fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem forward (p q : I → ℝ) (S : Finset I) (r : ℝ)
    (ok : ∃ d, ∀ i ∈ S, Aligned (p i) (q i) d r) :
    ∀ s t, Works Q p q S s t (r+1/2) := by
  obtain ⟨d,ok⟩ := ok
  apply (robust p q h ..).mpr
  intro i hi j hj
  have a := ((alignedIff ..).mp (ok i hi)).1
  have b := ((alignedIff ..).mp (ok j hj)).2
  have c := (sandwich h p q i j).2
  linarith

theorem recover (p q : I → ℝ) (S : Finset I) (s t r : ℝ)
    (ok : Works Q p q S s t r) :
    ∃ d, ∀ i ∈ S, Aligned (p i) (q i) d (r+1/2) := by
  obtain ⟨d,f⟩ := ok
  refine ⟨d-t+s, fun i hi => (alignedIff ..).mpr ?_⟩
  have a := (alignedIff ..).mp (f i hi)
  unfold lag at a
  have b := abs_le.mp (h.err (p i + s))
  have c := abs_le.mp (h.err (q i + t))
  constructor <;> linarith

theorem tight (r : ℝ) :
    ((∃ d, Aligned (Q (1/2)) (Q (3/2)) d r ∧
      Aligned (Q (3/2)) (Q (5/2)) d r) ↔ 1/2 ≤ r) ∧
    ((∃ d, Aligned (1/2) (3/2) d r ∧ Aligned (3/2) (5/2) d r) ↔ 0 ≤ r) ∧
    ((∃ d, Aligned (Q (-1/2)) (Q (1/2)) d r ∧
      Aligned (Q (1/2)) (Q (-1/2)) d r) ↔ 0 ≤ r) ∧
    ((∃ d, Aligned (-1/2) (1/2) d r ∧ Aligned (1/2) (-1/2) d r) ↔ 1/2 ≤ r) := by
  have p : Q (3/2) = 2 := by simpa using atEven h (3/2) 1 (by norm_num)
  have q : Q (5/2) = 2 := by simpa using atEven h (5/2) 1 (by norm_num)
  have z : Q (-1/2) = 0 := by simpa using atEven h (-1/2) 0 (by norm_num)
  rw [half h,p,q,z]
  simp only [alignedIff,Int.cast_ofNat,Int.cast_zero]
  refine ⟨?_,?_,?_,?_⟩
  all_goals constructor
  all_goals first | (rintro ⟨d,⟨a,b⟩,c,e⟩; linarith) | intro a
  · exact ⟨1,by constructor <;> constructor <;> linarith⟩
  · exact ⟨1,by constructor <;> constructor <;> linarith⟩
  · exact ⟨0,by constructor <;> constructor <;> linarith⟩
  · exact ⟨0,by constructor <;> constructor <;> linarith⟩

end
end IntervalCertificates.Acoustic.Phase
