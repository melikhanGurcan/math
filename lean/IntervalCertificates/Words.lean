import IntervalCertificates.Pentagons

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

inductive Letter where
 | a | b | c
 deriving DecidableEq

abbrev Word (m : ℕ) := Fin (m+1) → Letter
variable {m : ℕ}

def Legal (w : Word m) : Prop :=
  ∀ i : Fin m, ¬ (w i.castSucc = .a ∧ w i.succ = .b)

def paid (p q : Letter) : Prop := ¬ ((p = .a ∧ q = .c) ∨ (p = .c ∧ q = .b))
instance (p q : Letter) : Decidable (paid p q) := by unfold paid; infer_instance

/-- Generate the equation in the defining module so sibling proofs share it. -/
theorem feeRule (p q : Letter) :
    paid p q ↔ ¬ ((p = .a ∧ q = .c) ∨ (p = .c ∧ q = .b)) := by
  simp only [paid]

def uses (w : Word m) : Row m → Prop
  | .inl i => w i ≠ .b
  | .inr (.inl i) => w i ≠ .a
  | .inr (.inr i) => paid (w i.castSucc) (w i.succ)

instance (w : Word m) (r : Row m) : Decidable (uses w r) := by
  rcases r with i|i|i <;> simp only [uses] <;> infer_instance

theorem usesFirst (w : Word m) (i : Fin (m+1)) :
    uses w (.inl i) ↔ w i ≠ .b := Iff.rfl

theorem usesSecond (w : Word m) (i : Fin (m+1)) :
    uses w (.inr (.inl i)) ↔ w i ≠ .a := Iff.rfl

theorem usesExtra (w : Word m) (i : Fin m) :
    uses w (.inr (.inr i)) ↔ paid (w i.castSucc) (w i.succ) := Iff.rfl

def footprint (w : Word m) := univ.filter (uses w)
def cost (w : Word m) : ℕ := (footprint w).card

abbrev Weights (m : ℕ) := Row m → ℝ

def rows (u : Weights m) := univ.filter (fun r => 0 < u r)

def Balanced (u : Weights m) : Prop :=
  ∀ i : Fin m, link (u (A i.castSucc)) (u (B i.castSucc))
    (u (A i.succ)) (u (B i.succ)) (u (E i))

def Normal (u : Weights m) : Prop :=
  (∀ r, 0 ≤ u r) ∧ Balanced u ∧ (∑ r, u r) = 1

def Covers (S : Finset (Row m)) : Prop :=
  ∀ D, Cut m D → ∃ r ∈ D, r ∈ S

abbrev OptCert (m k : ℕ) := {u : Weights m // Normal u ∧ (rows u).card = k}
abbrev OptWord (m k : ℕ) := {w : Word m // Legal w ∧ cost w = k}

end
end IntervalCertificates.Pentagons
