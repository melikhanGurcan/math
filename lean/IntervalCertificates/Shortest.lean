import IntervalCertificates.Closed
import IntervalCertificates.Support

namespace IntervalCertificates.Room
open Endpoints
noncomputable section

/-- The same six-row multiplier remains shortest over the closed plateau. -/
theorem closedMinimum (t : ℝ) :
    good (together t) 6 ↔ -168/17 ≤ t ∧ t ≤ 540/17 := by
  constructor
  · intro h
    have hv := h.1
    rw [togetherValue] at hv
    exact (optimalClosedSlice t).mp hv
  · rintro ⟨lo,hi⟩
    have hv := (optimalClosedSlice t).mpr ⟨lo,hi⟩
    rw [← togetherValue t] at hv
    have hc : attains (together t) (combo (1/17) 0) :=
      comboDual _ _ _ (by norm_num) le_rfl (by norm_num) (zero_mul _)
    refine ⟨hv, ⟨_, hc, massSix⟩, ?_⟩
    intro u hu
    rcases lo.eq_or_lt with eq|lt
    · subst t
      exact Left.minimum u hu
    rcases hi.eq_or_lt with eq|gt
    · subst t
      exact Right.minimum u hu
    have hs := sliceUnique t lt gt
    rw [hs.unique hu hc, massSix]

/-- Among shifts with optimal radius 47/17, shortest certificates are
    unique precisely on a half-open interval. This concerns multipliers. -/
theorem uniqueShortest (t : ℝ) :
    (good (together t) 6 ∧ (∃! u, attains (together t) u ∧ rowMass u = 6)) ↔
    -168/17 < t ∧ t ≤ 540/17 := by
  rw [closedMinimum]
  constructor
  · rintro ⟨⟨lo,hi⟩,hu⟩
    refine ⟨lt_of_le_of_ne lo ?_, hi⟩
    intro eq
    subst t
    obtain ⟨h1,h2,hne,_⟩ := Left.exhibits
    exact hne (hu.unique ⟨h1,massSix⟩ ⟨h2,Left.alternative⟩)
  · rintro ⟨lo,hi⟩
    have hc : attains (together t) (combo (1/17) 0) :=
      comboDual _ _ _ (by norm_num) le_rfl (by norm_num) (zero_mul _)
    refine ⟨⟨lo.le,hi⟩,_,⟨hc,massSix⟩,?_⟩
    rintro u ⟨hu,h6⟩
    rcases hi.eq_or_lt with eq|lt
    · subst t
      rcases Right.classification u hu with h|h|h
      · exact h.1
      · exact False.elim (by have h7 := h.2; omega)
      · exact False.elim (by omega)
    exact (sliceUnique t lo lt).unique hu hc

end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.closedMinimum
#print axioms IntervalCertificates.Room.uniqueShortest
