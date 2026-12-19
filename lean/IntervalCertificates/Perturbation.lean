import IntervalCertificates.Words

/- Each block may have a different real slope. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

def LinkAt (t a b c d e : ℝ) : Prop :=
  a + b - c - d + e = 0 ∧ 2*b + c - d - t*e = 0

def BalancedAt (t : Fin m → ℝ) (u : Weights m) : Prop :=
  ∀ i : Fin m, LinkAt (t i) (u (A i.castSucc)) (u (B i.castSucc))
    (u (A i.succ)) (u (B i.succ)) (u (E i))

def NormalAt (t : Fin m → ℝ) (u : Weights m) : Prop :=
  (∀ r, 0 ≤ u r) ∧ BalancedAt t u ∧ (∑ r, u r) = 1

def IrredAt (t : Fin m → ℝ) (u : Weights m) : Prop :=
  NormalAt t u ∧ ∀ v, NormalAt t v → rows v ⊆ rows u → rows u ⊆ rows v

theorem atTwo (u : Weights m) : NormalAt (fun _ => 2) u ↔ Normal u := Iff.rfl

end
end IntervalCertificates.Pentagons
