import IntervalCertificates.ClockRouteCounts

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
/- Work slots are indivisible. A lane can finish once both its work
   requirement and its separate update cap are met. Prefix j records
   how many updates the unrestricted lane needs in its first j slots. -/
structure Lane where
  work : ℕ
  pos : 0 < work
  updates : ℕ → ℕ
  start : updates 0 = 0
  mono : ∀ i j, i ≤ j → updates i ≤ updates j
  finish : ∀ j, work ≤ j → updates j = updates work

namespace Lane
variable (p g : Lane) (D B t : ℕ)

/-- A first blocked prefix cannot be repaired by moving to a longer prefix. -/
def accepts (q : Lane) (cap slots : ℕ) :=
  q.work ≤ slots ∧ ∀ j, j ≤ slots → q.updates j ≤ cap

theorem eligibility : p.accepts D B ↔ p.work ≤ B ∧ p.updates p.work ≤ D := by
  refine ⟨fun h => ⟨h.1,h.2 p.work h.1⟩,?_⟩
  rintro ⟨n,s⟩
  exact ⟨n,fun j h => (p.mono j B h).trans ((p.finish B n).le.trans s)⟩

/-- Odd slots belong to the first lane. Slots of a blocked lane may idle. -/
def arrived (x y : Lane) (cap turns : ℕ) :=
  x.accepts cap ((turns+1)/2) ∨ y.accepts cap (turns/2)

theorem deadline : arrived p g D t ↔
    (2*p.work ≤ t+1 ∧ p.updates p.work ≤ D) ∨
    (2*g.work ≤ t ∧ g.updates g.work ≤ D) := by
  unfold arrived
  rw [eligibility,eligibility]
  omega

theorem capTest : arrived p g D (2*B) ↔ p.accepts D B ∨ g.accepts D B := by
  unfold arrived
  rw [show (2*B+1)/2 = B by omega,show (2*B)/2 = B by omega]

theorem firstSlot (h : p.accepts D B) (q : Lane) :
    arrived p q D (2*p.work-1) := by
  rw [deadline]
  have a := (eligibility ..).mp h
  exact Or.inl ⟨by have := p.pos;omega,a.2⟩

theorem secondSlot (h : g.accepts D B) (q : Lane) :
    arrived q g D (2*g.work) := by
  rw [deadline]
  exact Or.inr ⟨le_rfl,((eligibility ..).mp h).2⟩

theorem lastSlot (eq : g.work = B) (yes : g.accepts D B) (no : ¬p.accepts D B) :
    arrived p g D (2*B) ∧ ∀ n < 2*B, ¬arrived p g D n := by
  refine ⟨(capTest ..).mpr (Or.inr yes),?_⟩
  rw [eligibility] at no
  intro n h f
  rw [deadline] at f
  omega

theorem updateBill :
    min D (p.updates ((t+1)/2)) + min D (g.updates (t/2)) ≤ 2*D := by omega

theorem workBill : min p.work ((t+1)/2) + min g.work (t/2) ≤ t := by omega

end Lane

/-- The three update cap suffices for both separate routes. In the same
    concrete example the simultaneous route exceeds every fixed cap. -/
theorem arbitraryExcess (K : ℕ) :
    ∃ m : ℕ, K < m-2 ∧ 3 < m-2 ∧
      counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m 3 3 (m-2) :=
  ⟨K+6,by omega,by omega,exactCounts (by omega)⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
