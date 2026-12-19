import IntervalCertificates.AutomatonUpper
import IntervalCertificates.AutomatonWitness
import IntervalCertificates.AutomatonReal

namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open Finset
variable {m : ℕ} {t : Fin m → ℝ} {S : Finset (Row m)} {n : ℕ}

theorem tableCorrect {k : Fin 7} {p q : Fin 6} {b : Bool} :
    step k p b q ↔ stepB k p b q = true :=
  ⟨stepToTable,tableToStep⟩

/-- Complete equivalence for labelled support sets, including empty chains.
    The final-state test removes the zero path before normalization. -/
theorem supportPathIff : (∃ u, NormalAt t u ∧ rows u = S) ↔
    ∃ p b, Path (digit ∘ t) p b ∧ p (Fin.last m) ≠ 0 ∧ readRows p b = S := by
  rw [localPathIff]
  simp only [LocalPath,Path,tableCorrect]

/-- The projected count really counts positive extra-row weights. -/
theorem projectionPathIff : (∃ u, NormalAt t u ∧ (univ.filter fun i => 0 < u (E i)).card = n) ↔
    ∃ p b, Path (digit ∘ t) p b ∧ p (Fin.last m) ≠ 0 ∧
      (univ.filter fun i => b i = true).card = n := by
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨p,b,hp,hl,hr⟩ := supportPathIff.mp ⟨u,h,rfl⟩
    exact ⟨p,b,hp,hl,congrArg card (bitsOfRows hr.symm).symm⟩
  · rintro ⟨p,b,hp,hl,rfl⟩
    obtain ⟨u,h,hr⟩ := supportPathIff.mpr ⟨p,b,hp,hl,rfl⟩
    exact ⟨u,h,congrArg card (bitsOfRows hr)⟩

/-- Every digit string is realized, in the same order, by real slopes. -/
theorem realized (w : Fin m → Fin 7) : digit ∘ (slope ∘ w) = w := by
  funext i
  exact digitSlope _

def accepts (w : Fin m → Fin 7) (S : Finset (Row m)) : Prop :=
  ∃ p b, Path w p b ∧ p (Fin.last m) ≠ 0 ∧ readRows p b = S

theorem sameLanguage {s : Fin m → ℝ} :
    SameSupports s t ↔ ∀ U, accepts (digit ∘ s) U ↔ accepts (digit ∘ t) U := by
  simp only [SameSupports,accepts,supportPathIff]

theorem sameMinimalLanguage {s : Fin m → ℝ} :
    SameMinimalSupports s t ↔ ∀ U, accepts (digit ∘ s) U ↔ accepts (digit ∘ t) U :=
  minimalSupportsIff.trans sameLanguage

end
end IntervalCertificates.Pentagons.Automaton
