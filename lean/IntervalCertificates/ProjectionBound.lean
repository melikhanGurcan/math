import IntervalCertificates.LanguageCounts

/- Maximum of the shortest extra-row counts. This is the arithmetic
   part of the argument for the explicit reverse transition table.
   The reduction from real certificates to the table is separate. -/
namespace IntervalCertificates.Pentagons.Projection
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- Take the best outgoing continuation plus the fee of the current state.
    Index zero is absorbing. The initial state has index one. -/
def advance (v : Fin 16 → ℕ) : Fin 16 → ℕ :=
  ![v 0,
    max (max (max (v 2) (v 3)) (v 4)) (v 5),
    max (max (max (v 6) (v 7)) (v 8)) (v 9),
    max (v 7) (v 8),
    max (max (v 10) (v 11)) (v 8),
    max (max (max (max (max (v 12) (v 13)) (v 14)) (v 11)) (v 8)) (v 9),
    (max (v 0) (v 1)) + 1,
    (v 0) + 1,
    (v 0) + 1,
    (max (max (max (max (v 2) (v 3)) (v 4)) (v 0)) (v 1)) + 1,
    (v 0) + 1,
    (v 0) + 1,
    (max (max (max (max (v 6) (v 7)) (v 8)) (v 0)) (v 1)) + 1,
    (max (max (max (v 7) (v 8)) (v 0)) (v 15)) + 1,
    (max (max (max (max (v 10) (v 11)) (v 8)) (v 0)) (v 15)) + 1,
    max (v 3) (v 4)]

def values : ℕ → Fin 16 → ℕ :=
  Nat.rec (motive := fun _ => Fin 16 → ℕ) (fun _ => 0) (fun _ v => advance v)

theorem next (n : ℕ) : values (n+1) = advance (values n) := rfl

private def phase0 (t : ℕ) : Fin 16 → ℕ :=
  ![0, 2 + t, 2 + t, 1, 1, 2 + t, 2 + t, 1, 1, 2 + t, 1, 1, 2 + t, 2, 2, 1]

private def phase1 (t : ℕ) : Fin 16 → ℕ :=
  ![0, 2 + t, 2 + t, 1, 1, 2 + t, 3 + t, 1, 1, 3 + t, 1, 1, 3 + t, 2, 2, 1]

private def phase2 (t : ℕ) : Fin 16 → ℕ :=
  ![0, 2 + t, 3 + t, 1, 1, 3 + t, 3 + t, 1, 1, 3 + t, 1, 1, 4 + t, 2, 2, 1]

private def phase3 (t : ℕ) : Fin 16 → ℕ :=
  ![0, 3 + t, 3 + t, 1, 1, 4 + t, 3 + t, 1, 1, 4 + t, 1, 1, 4 + t, 2, 2, 1]

private theorem change0 (t : ℕ) : advance (phase0 t) = phase1 t := by
  funext i
  fin_cases i
  · change 0 = 0
    rfl
  · change max (max (max (2 + t) (1)) (1)) (2 + t) = 2 + t
    omega
  · change max (max (max (2 + t) (1)) (1)) (2 + t) = 2 + t
    omega
  · change max (1) (1) = 1
    omega
  · change max (max (1) (1)) (1) = 1
    omega
  · change max (max (max (max (max (2 + t) (2)) (2)) (1)) (1)) (2 + t) = 2 + t
    omega
  · change (max (0) (2 + t)) + 1 = 3 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (2 + t) (1)) (1)) (0)) (2 + t)) + 1 = 3 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (2 + t) (1)) (1)) (0)) (2 + t)) + 1 = 3 + t
    omega
  · change (max (max (max (1) (1)) (0)) (1)) + 1 = 2
    omega
  · change (max (max (max (max (1) (1)) (1)) (0)) (1)) + 1 = 2
    omega
  · change max (1) (1) = 1
    omega

private theorem change1 (t : ℕ) : advance (phase1 t) = phase2 t := by
  funext i
  fin_cases i
  · change 0 = 0
    rfl
  · change max (max (max (2 + t) (1)) (1)) (2 + t) = 2 + t
    omega
  · change max (max (max (3 + t) (1)) (1)) (3 + t) = 3 + t
    omega
  · change max (1) (1) = 1
    omega
  · change max (max (1) (1)) (1) = 1
    omega
  · change max (max (max (max (max (3 + t) (2)) (2)) (1)) (1)) (3 + t) = 3 + t
    omega
  · change (max (0) (2 + t)) + 1 = 3 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (2 + t) (1)) (1)) (0)) (2 + t)) + 1 = 3 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (3 + t) (1)) (1)) (0)) (2 + t)) + 1 = 4 + t
    omega
  · change (max (max (max (1) (1)) (0)) (1)) + 1 = 2
    omega
  · change (max (max (max (max (1) (1)) (1)) (0)) (1)) + 1 = 2
    omega
  · change max (1) (1) = 1
    omega

private theorem change2 (t : ℕ) : advance (phase2 t) = phase3 t := by
  funext i
  fin_cases i
  · change 0 = 0
    rfl
  · change max (max (max (3 + t) (1)) (1)) (3 + t) = 3 + t
    omega
  · change max (max (max (3 + t) (1)) (1)) (3 + t) = 3 + t
    omega
  · change max (1) (1) = 1
    omega
  · change max (max (1) (1)) (1) = 1
    omega
  · change max (max (max (max (max (4 + t) (2)) (2)) (1)) (1)) (3 + t) = 4 + t
    omega
  · change (max (0) (2 + t)) + 1 = 3 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (3 + t) (1)) (1)) (0)) (2 + t)) + 1 = 4 + t
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (3 + t) (1)) (1)) (0)) (2 + t)) + 1 = 4 + t
    omega
  · change (max (max (max (1) (1)) (0)) (1)) + 1 = 2
    omega
  · change (max (max (max (max (1) (1)) (1)) (0)) (1)) + 1 = 2
    omega
  · change max (1) (1) = 1
    omega

private theorem change3 (t : ℕ) : advance (phase3 t) = phase0 (t+2) := by
  funext i
  fin_cases i
  · change 0 = 0
    rfl
  · change max (max (max (3 + t) (1)) (1)) (4 + t) = 2 + (t+2)
    omega
  · change max (max (max (3 + t) (1)) (1)) (4 + t) = 2 + (t+2)
    omega
  · change max (1) (1) = 1
    omega
  · change max (max (1) (1)) (1) = 1
    omega
  · change max (max (max (max (max (4 + t) (2)) (2)) (1)) (1)) (4 + t) = 2 + (t+2)
    omega
  · change (max (0) (3 + t)) + 1 = 2 + (t+2)
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (3 + t) (1)) (1)) (0)) (3 + t)) + 1 = 2 + (t+2)
    omega
  · change (0) + 1 = 1
    omega
  · change (0) + 1 = 1
    omega
  · change (max (max (max (max (3 + t) (1)) (1)) (0)) (3 + t)) + 1 = 2 + (t+2)
    omega
  · change (max (max (max (1) (1)) (0)) (1)) + 1 = 2
    omega
  · change (max (max (max (max (1) (1)) (1)) (0)) (1)) + 1 = 2
    omega
  · change max (1) (1) = 1
    omega


theorem cycle (n : ℕ) : values (4*n+4) = phase0 (2*n) := by
  induction n with
  | zero => funext i; fin_cases i <;> decide
  | succ n ih =>
    rw [show 4*(n+1)+4 = 4*n+4+1+1+1+1 by omega, next, next, next, next, ih,
      change0,change1,change2,change3, Nat.mul_succ]

theorem worst (m : ℕ) :
    values m 1 = 2*(m/4) + if m % 4 = 3 then 1 else 0 := by
  by_cases h : m < 4
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  let k := m/4 - 1
  have hk : m = 4*k+4 ∨ m = 4*k+4+1 ∨ m = 4*k+4+1+1 ∨ m = 4*k+4+1+1+1 := by
    dsimp [k]; omega
  have v : values m 1 = 2 + 2*k + if m % 4 = 3 then 1 else 0 := by
    rcases hk with e|e|e|e
    · rw [e,cycle]
      change 2+2*k = _
      split <;> omega
    · rw [e,next,cycle,change0]
      change 2+2*k = _
      split <;> omega
    · rw [e,next,next,cycle,change0,change1]
      change 2+2*k = _
      split <;> omega
    · rw [e,next,next,next,cycle,change0,change1,change2]
      change 3+2*k = _
      split <;> omega
  rw [v]
  dsimp [k]
  omega

/-- Inverting the exact worst cost gives the necessary length for a
    positive singleton to occur, with a one-block parity correction. -/
theorem threshold (m k : ℕ) :
    k ≤ values m 1 ↔ 2*k + k%2 ≤ m := by
  rw [worst]
  split <;> omega

end
end IntervalCertificates.Pentagons.Projection
