import IntervalCertificates.Multipliers
import IntervalCertificates.Improvement
import IntervalCertificates.Perimeter
import IntervalCertificates.CutCounts

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

/-- A unit-sum nonnegative combination cancelling the displayed primal matrix. -/
def DualPoint (u : Weights m) : Prop :=
  (∀ r, 0 ≤ u r) ∧ (∀ x : Point m, (∑ r, u r * rowValue x r) = 0) ∧ (∑ r, u r) = 1

/-- Minimum is stated by comparison with all other dual points. -/
def Shortest (u : Weights m) : Prop :=
  DualPoint u ∧ ∀ v : Weights m, DualPoint v → (rows u).card ≤ (rows v).card

theorem shortestIff (u : Weights m) :
    Shortest u ↔ Normal u ∧ (rows u).card = (5*m+4)/3 := by
  constructor
  · rintro ⟨h,g⟩
    have hu := (normalIff u).mpr h
    obtain ⟨v,hv,hk⟩ := minimumExists m
    exact ⟨hu,le_antisymm ((g v ((normalIff v).mp hv)).trans hk.le) (normalLower hu)⟩
  · rintro ⟨h,hk⟩
    exact ⟨(normalIff u).mp h,fun v hv => hk.le.trans (normalLower ((normalIff v).mpr hv))⟩

/-- Radius, minimum support and multiplicity for the primal row coefficients. -/
theorem fullSystem (m : ℕ) :
    Primal (∅ : Finset (Row m)) (fun _ => (0,0)) 1 ∧
    (∀ x : Point m, ∀ ρ, Primal ∅ x ρ → 1 ≤ ρ) ∧
    (∀ u : Weights m, Shortest u → (rows u).card = (5*m+4)/3) ∧
    Nonempty ({u : Weights m // Shortest u} ≃ Fin (nShortest m)) := by
  obtain ⟨v,hv,_⟩ := minimumExists m
  obtain ⟨e⟩ := certificateCount m
  let eqv : {u : Weights m // Shortest u} ≃ OptCert m ((5*m+4)/3) :=
    { toFun u := ⟨u.val,(shortestIff _).mp u.property⟩
      invFun u := ⟨u.val,(shortestIff _).mpr u.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨originFeasible _,fun _ _ hp => remainingBound hv (by simp) hp,
    fun _ h => ((shortestIff _).mp h).2, ⟨eqv.trans e⟩⟩

end
end IntervalCertificates.Pentagons
