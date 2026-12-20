import IntervalCertificates.SharedCenter

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared
open Finset
noncomputable section

/-- Let m be the multiple of the number of windows just below or equal to
    the smaller coverage. We need only this multiple and the next one. -/
def ceilingGap (a b h : ℕ) :=
  let m := h * (min a b / h)
  max m (min (min a b) (a+b - (m+h)))

theorem twoMultiples {a b h g : ℕ} (pos : 0 < h) :
    (∃ k, g ≤ h*k ∧ g ≤ a ∧ g ≤ b ∧ g + h*k ≤ a+b) ↔
    g ≤ ceilingGap a b h := by
  let q := min a b / h
  have low : h*q ≤ min a b := Nat.mul_div_le _ _
  have high : min a b < h*(q+1) := by
    have lt : min a b / h < q+1 := Nat.lt_succ_self _
    exact (Nat.div_lt_iff_lt_mul pos).mp lt |>.trans_eq (Nat.mul_comm ..)
  rw [Nat.mul_succ] at high
  change _ ↔ g ≤ max (h*q) (min (min a b) (a+b - (h*q+h)))
  constructor
  · rintro ⟨k,hk,x,y,z⟩
    rcases lt_or_ge q k with lt|ge
    · have l := Nat.mul_le_mul_left h (show q+1 ≤ k by omega)
      rw [Nat.mul_succ] at l
      omega
    have l := Nat.mul_le_mul_left h ge
    omega
  intro upper
  by_cases le : g ≤ h*q
  · exact ⟨q,by omega⟩
  refine ⟨q+1,?_⟩
  rw [Nat.mul_succ]
  omega

/-- The upper bound uses only the window count and the two individual
    optimal coverage counts. The records can have different sizes. -/
theorem gapBound {I : Type} [DecidableEq I] {s u : Finset I} {ε : ℝ}
    {h : ℕ} (pos : 0 ≤ ε) (sep : Disjoint s u) (t : I → ℝ) (hp : 0 < h) :
    gap t ε s u h ≤ ceilingGap (hits t ε s h) (hits t ε u h) h :=
  (twoMultiples hp).mp (spacing pos sep t h)

/-- The bound equals the smaller coverage exactly when the two coverage
    counts bracket an integer multiple of the centre allowance. -/
theorem whole {a b h : ℕ} (pos : 0 < h) :
    ceilingGap a b h = min a b ↔
    ∃ k, min a b ≤ h*k ∧ h*k ≤ max a b := by
  have hi : ceilingGap a b h ≤ min a b := by
    obtain ⟨_,_,u,v,_⟩ := (@twoMultiples a b h (ceilingGap a b h) pos).mpr le_rfl
    omega
  constructor
  · intro eq
    obtain ⟨k,w⟩ := (@twoMultiples a b h (min a b) pos).mpr eq.ge
    exact ⟨k,by omega⟩
  rintro ⟨k,w⟩
  exact le_antisymm hi ((twoMultiples pos).mp ⟨k,by omega⟩)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared
