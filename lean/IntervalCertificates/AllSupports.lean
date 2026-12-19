import IntervalCertificates.Stability
import IntervalCertificates.DecompositionAt

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ} {t : Fin m → ℝ}

/-- Test a support itself, including nonminimal supports. -/
theorem allSupportsAt (ht : ∀ i, 1 < t i) (S : Finset (Row m)) :
    (∃ u, NormalAt t u ∧ rows u = S) ↔
    S.Nonempty ∧ ∀ r ∈ S, ∃ T, MinimalCover T ∧ r ∈ T ∧ T ⊆ S := by
  rw [supportDecompositionAt]
  apply and_congr_right
  intro _
  constructor
  · intro h r hr
    obtain ⟨v,hv,mem,sub⟩ := h r hr
    exact ⟨rows v,(minimalRowsAt ht hv.1).mp hv,mem,sub⟩
  · intro h r hr
    obtain ⟨T,hT,mem,sub⟩ := h r hr
    obtain ⟨v,he⟩ := realizeAt ht hT
    exact ⟨v.val,v.property,he.symm ▸ mem,he.symm ▸ sub⟩

theorem exactStability (t : Fin m → ℝ) :
    (∀ S, (∃ u, NormalAt t u ∧ rows u = S) ↔ (∃ u : Weights m, Normal u ∧ rows u = S)) ↔
    ∀ i, 1 < t i := by
  constructor
  · intro h
    apply (sharpStability t).mp
    exact fun u => (h _).mpr ⟨u.val,u.property.1,rfl⟩
  · intro ht S
    have h₂ : ∀ i : Fin m, 1 < (fun _ => (2 : ℝ)) i := by intro i; norm_num
    exact (allSupportsAt ht S).trans (allSupportsAt h₂ S).symm

/-- Row deletion tests ask for some certificate avoiding every deleted row. -/
theorem avoidingAt (ht : ∀ i, 1 < t i) (D : Finset (Row m)) :
    (∃ u, NormalAt t u ∧ Disjoint (rows u) D) ↔
    ∃ u : Weights m, Normal u ∧ Disjoint (rows u) D := by
  constructor
  · rintro ⟨u,hu,hd⟩
    obtain ⟨v,hv,he⟩ := ((exactStability t).mpr ht _).mp ⟨u,hu,rfl⟩
    exact ⟨v,hv,he.symm ▸ hd⟩
  · rintro ⟨u,hu,hd⟩
    obtain ⟨v,hv,he⟩ := ((exactStability t).mpr ht _).mpr ⟨u,hu,rfl⟩
    exact ⟨v,hv,he.symm ▸ hd⟩

end
end IntervalCertificates.Pentagons
