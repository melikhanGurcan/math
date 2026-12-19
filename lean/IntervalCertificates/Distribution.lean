import IntervalCertificates.LinearSystem
import IntervalCertificates.Irreducible
import IntervalCertificates.Coefficients
import IntervalCertificates.Fibres

/- Counts of inclusion-minimal normalized real weights by support size. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

theorem allIrreducibles (m : ℕ) :
    Nonempty (Irreducibles m ≃ Fin (total m)) := by
  obtain ⟨b,_⟩ := irreducibleBijection m
  obtain ⟨c⟩ := essentialCount m
  exact ⟨b.symm.trans c⟩

/-- Deficit is encoded by addition, so large k cannot produce a truncated size. -/
abbrev SizeClass (m k : ℕ) :=
  {u : Irreducibles m // (rows u.val).card + k = 2*m+1}

theorem exactFibre (m k : ℕ) :
    Nonempty (SizeClass m k ≃ Fin (frequency (m+1) k)) := by
  obtain ⟨b⟩ := fibreBijection m k
  obtain ⟨c⟩ := essentialFibreCount m k
  let rearrange : {w : EssentialWords m // acbCount w.val = k} ≃
      {w : Word m // Legal w ∧ Essential w ∧ acbCount w = k} :=
    { toFun w := ⟨w.val.val, w.val.property.1,w.val.property.2,w.property⟩
      invFun w := ⟨⟨w.val,w.property.1,w.property.2.1⟩,w.property.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨b.symm.trans (rearrange.trans c)⟩

/-- All coefficients as actual cardinalities. The division in the upper
    summation index is natural-number division. -/
theorem distributionFormula (m k r : ℕ) (h : m+1 = 3*k+r) :
    Nonempty (SizeClass m k ≃ Fin
      (∑ j ∈ range (r/2+1), 2^(r-2*j) * Nat.choose (k+j) k *
        Nat.choose (k+r-2*j) k)) := by
  obtain ⟨e⟩ := exactFibre m k
  exact ⟨e.trans (finCongr (by rw [h,coefficientFormula]))⟩

theorem emptyFibre (m k : ℕ) (h : m+1 < 3*k) :
    IsEmpty (SizeClass m k) := by
  obtain ⟨e⟩ := exactFibre m k
  refine ⟨fun u => ?_⟩
  have hl := (e u).isLt
  exact Nat.not_lt_zero _ (lt_of_lt_of_le hl (belowDegree _ _ h).le)

end
end IntervalCertificates.Pentagons
