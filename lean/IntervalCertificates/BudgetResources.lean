import IntervalCertificates.BudgetProjection
import IntervalCertificates.IsolatedInverse

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

variable {n N M r : ℕ} {d f : Bool → ℕ} {K : ℕ → Prop}

/-- Existence using one position per site and a finite index for each group. -/
def Physical (n N M : ℕ) (d f : Bool → ℕ) (K : ℕ → Prop) :=
  ∃ (g : ℕ) (a : ℕ → Isolated.Group) (s : Schedule (Site g a) n N g),
    Fintype.card (Site g a) = M ∧ ∀ q, Feasible s.room d f q ↔ K q

theorem physicalIff (hn : 2 ≤ n) (hN : n ≤ N) :
    Physical n N M d f K ↔ Isolated.Realizes n N M (cap d) (cap f) K := by
  constructor
  · rintro ⟨g,a,s,tot,eq⟩
    have t := s.project d f
    rw [tot,show Feasible s.room d f = K from funext fun q => propext (eq q)] at t
    exact t
  intro h
  obtain ⟨g,a,s,tot,_,_,eq⟩ := liftCounts hn hN h (fun _ _ => 0) (by simp)
  exact ⟨g,a,s,tot,eq⟩

theorem resourceIff (hn : 2 ≤ n) (hN : n ≤ N) (multi : 2 ≤ r) :
    (∃ K u, Physical n N M d f K ∧ Isolated.Ends K r u) ↔
    Isolated.Enough n N M (cap d) (cap f) r := by
  simp only [physicalIff hn hN]
  exact Isolated.resourceIff multi

theorem inverseIff {k m : ℕ → ℕ} (hn : 2 ≤ n) (hN : n ≤ N)
    (lo : N - cap f - cap d ≤ n) (pos : 3 ≤ N - cap f - cap d)
    (t : Isolated.Target (N-cap f-cap d) r k m) :
    Physical n N M d f (Isolated.Desired r (cap d) k m) ↔
    (∀ i < r, cap d + m i ≤ M) ∧ (∑ i ∈ range r, m i) ≤ M := by
  rw [physicalIff hn hN]
  exact Isolated.inverseIff lo pos t

end
end IntervalCertificates.Acoustic.Budget
