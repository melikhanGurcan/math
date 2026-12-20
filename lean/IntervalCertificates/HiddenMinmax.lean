import IntervalCertificates.HiddenLoad
import IntervalCertificates.HiddenSlope

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type} {ε : ℝ} {s : Finset I} {t : I → ℝ} {d h : ℕ}

/-- One subset simultaneously attains the untruncated dual equality
    at two successive budgets. Its load is exactly the drop saving. -/
theorem adjacent (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h : ℕ) :
    ∃ p ⊆ s, load t ε p = saving t ε s h ∧
      p.card = cost t ε s h + h * load t ε p ∧
      p.card = cost t ε s (h+1) + (h+1) * load t ε p := by
  obtain ⟨p,sub,cap,e⟩ := (pricePacking pos t s (saving t ε s h)).1
  rw [priceEq pos] at e
  have u := loadLe cap
  have v := weakBound sub (atMost t ε p) (attained t ε s (h+1))
  rw [Nat.succ_mul] at v
  have w := Nat.mul_le_mul_left h u
  have z := saveEq t ε s h
  have eq : load t ε p = saving t ε s h := by omega
  refine ⟨p,sub,eq,by rw [eq,e],?_⟩
  rw [eq,Nat.succ_mul]
  omega

/-- The exact value over all subsets, including the empty certificate.
    Natural subtraction is truncated. The attaining subset above has
    nonnegative difference before truncation. -/
theorem minmax (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h : ℕ) :
    cost t ε s h = s.powerset.sup (fun p => p.card - h * load t ε p) := by
  apply le_antisymm
  · obtain ⟨p,sub,_,e,_⟩ := adjacent pos t s h
    have w : p.card - h * load t ε p ≤
        s.powerset.sup (fun a => a.card - h * load t ε a) :=
      le_sup (f := fun a => a.card - h * load t ε a) (mem_powerset.mpr sub)
    omega
  exact Finset.sup_le (f := fun a : Finset I => a.card - h * load t ε a) fun p hp => lower t ε h (mem_powerset.mp hp)

/-- Mixed losses require no existential deletion set in the dual test. -/
theorem mixedIff (pos : 0 ≤ ε) :
    Can t ε s d h ↔ ∀ p ⊆ s, p.card ≤ d + h * load t ε p := by
  refine ⟨fun ok p sub => weakBound sub (atMost t ε p) ok,fun bound => ?_⟩
  obtain ⟨p,sub,_,e,_⟩ := adjacent pos t s h
  exact costIff.mpr (by have := bound p sub; omega)

/-- An impossible record always has a single strict subset inequality
    as a witness. This includes zero budgets and zero-width windows. -/
theorem refutedIff (pos : 0 ≤ ε) :
    ¬ Can t ε s d h ↔ ∃ p ⊆ s, d + h * load t ε p < p.card := by
  classical
  rw [mixedIff pos]
  simp

end
end IntervalCertificates.Acoustic.Hidden.Residual
