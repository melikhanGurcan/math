import IntervalCertificates.GroupCountDual

/- Fixed-cardinality price translations preserve the doubled
   matching certificate. Vertex potentials shift once each, while
   odd-cut coefficients retain their signs and magnitudes. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {H T P : Edges} {w : Finset ℕ → ℤ}
variable {y : ℕ → ℤ} {z : Finset ℕ → ℤ}

theorem translateSum {α : Type*} (S : Finset α) (f : α → ℤ) (a : ℤ) :
    (∑ i ∈ S, (f i + a)) = (∑ i ∈ S, f i) + (S.card : ℤ) * a := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]

theorem translateDual (sim : Simple V H) (a : ℤ) :
    Prices V H (fun e => w e + a) (fun i => y i + a) P z ↔ Prices V H w y P z := by
  have eq (e : Finset ℕ) (h : e ∈ H) :
      ((∑ i ∈ e, (y i + a)) + (∑ A ∈ P, cutFee z e A) ≤ 2 * (w e + a)) ↔
      ((∑ i ∈ e, y i) + (∑ A ∈ P, cutFee z e A) ≤ 2 * w e) := by
    rw [translateSum,(sim e h).2]
    omega
  exact ⟨fun h => ⟨h.sets,fun e m => (eq e m).mp (h.inequalities e m)⟩,
    fun h => ⟨h.sets,fun e m => (eq e m).mpr (h.inequalities e m)⟩⟩

theorem translateTight (p : Perfect V H T) (a : ℤ) :
    ((∑ i ∈ V, (y i + a)) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ T, (w e + a))) ↔
    ((∑ i ∈ V, y i) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ T, w e)) := by
  have size := p.pack
  change (verts T).card = 2 * T.card at size
  rw [p.cover] at size
  rw [translateSum,translateSum,size,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  omega

theorem translatedOptimum (sim : Simple V H) (p : Perfect V H T) (a : ℤ)
    (prices : Prices V H (fun e => w e + a) (fun i => y i + a) P z)
    (tight : (∑ i ∈ V, (y i + a)) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ T, (w e + a))) :
    ∀ M, Perfect V H M → weight w T ≤ weight w M :=
  (doubledOptimal sim ((translateDual sim a).mp prices) p ((translateTight p a).mp tight)).2

end
end IntervalCertificates.Acoustic.Capacity.Berge
