import IntervalCertificates.Multipliers

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

def MinimalCover (S : Finset (Row m)) : Prop :=
  Covers S ∧ ∀ T, Covers T → T ⊆ S → S ⊆ T

def Irreducible (u : Weights m) : Prop :=
  Normal u ∧ ∀ v, Normal v → rows v ⊆ rows u → rows u ⊆ rows v

def leftA (w : Word m) (i : Fin (m+1)) : Prop :=
  ∃ j : Fin m, j.succ = i ∧ w j.castSucc = .a

def rightB (w : Word m) (i : Fin (m+1)) : Prop :=
  ∃ j : Fin m, j.castSucc = i ∧ w j.succ = .b

theorem priorCharacter (w : Word m) (i : Fin (m+1)) :
    leftA w i ↔ ∃ j : Fin m, j.succ = i ∧ w j.castSucc = .a := by
  simp only [leftA]

theorem nextCharacter (w : Word m) (i : Fin (m+1)) :
    rightB w i ↔ ∃ j : Fin m, j.castSucc = i ∧ w j.succ = .b := by
  simp only [rightB]

def Essential (w : Word m) : Prop :=
  ∀ i, w i = .c → leftA w i ∨ rightB w i

end
end IntervalCertificates.Pentagons
