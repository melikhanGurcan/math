import IntervalCertificates.AutomatonDefs
import IntervalCertificates.ProjectionBound

/- The reverse sweep computes the least number of active extra rows.
   An absent starting pair that attains the minimum can be extended
   backwards for free. Its state discards the other five upper bounds. -/
namespace IntervalCertificates.Pentagons.Projection
open Automaton
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def fee : Fin 16 → ℕ :=
  ![0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,0]

/-- Values 0, 1, 2 are relative costs. A 3 marks impossibility.
    In state zero every lower bound is zero, but only the absent
    state is required to attain its bound. -/
def offset : Fin 16 → Fin 6 → ℕ :=
  ![![0,0,0,0,0,0],
    ![3,0,0,0,0,0],
    ![3,0,0,0,3,3],
    ![1,0,0,0,3,3],
    ![1,0,0,0,1,1],
    ![3,0,0,0,1,1],
    ![3,0,3,3,3,3],
    ![1,0,3,3,3,3],
    ![1,0,1,1,1,1],
    ![3,0,1,1,1,1],
    ![1,0,1,1,3,3],
    ![1,0,1,1,2,2],
    ![3,0,1,1,3,3],
    ![2,0,1,1,3,3],
    ![2,0,1,1,2,2],
    ![1,0,0,0,0,0]]

def go : Fin 16 → Fin 7 → Fin 16 :=
  ![![0,0,0,0,0,0,0],
    ![2,3,4,4,4,4,5],
    ![6,6,6,7,8,8,9],
    ![7,7,7,7,8,8,8],
    ![10,10,11,11,8,8,8],
    ![12,13,14,11,8,8,9],
    ![0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![2,3,4,4,4,0,1],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![6,6,6,7,8,0,1],
    ![7,7,7,7,8,0,15],
    ![10,10,11,11,8,0,15],
    ![3,3,4,4,4,4,4]]

def valid (q : Fin 16) (a : Fin 7) : Prop := q ≠ 6 ∨ 5 ≤ a.val

instance (q : Fin 16) (a : Fin 7) : Decidable (valid q a) := by
  unfold valid
  infer_instance

def cert (q : Fin 16) (i : Fin 6) : Prop :=
  offset q i < 3 ∧ (q ≠ 0 ∨ i = 0)

instance (q : Fin 16) (i : Fin 6) : Decidable (cert q i) := by
  unfold cert
  infer_instance

theorem lowerStep (q : Fin 16) : ∀ (a : Fin 7) (i j : Fin 6) (b : Bool),
    stepB a i b j = true → offset q j < 3 →
    valid q a ∧ offset (go q a) i < 3 ∧
    fee q + offset (go q a) i ≤ b.toNat + offset q j := by
  fin_cases q <;> decide +kernel

theorem attainStep (q : Fin 16) : ∀ (a : Fin 7) (i : Fin 6),
    valid q a → cert (go q a) i →
    ∃ (j : Fin 6) (b : Bool), stepB a i b j = true ∧ cert q j ∧
    fee q + offset (go q a) i = b.toNat + offset q j := by
  fin_cases q <;> decide +kernel

theorem basePoint : ∀ q : Fin 16, ∃ i, cert q i ∧ offset q i = 0 := by decide

theorem terminal : ∀ i : Fin 6, (offset 1 i < 3 ↔ i ≠ 0) ∧
    (i ≠ 0 → offset 1 i = 0) := by decide

theorem advanceLe (v : Fin 16 → ℕ) (q : Fin 16) (n : ℕ) :
    advance v q ≤ n ↔ ∀ a : Fin 7, valid q a → v (go q a) + fee q ≤ n := by
  fin_cases q
  · change (v 0) ≤ n ↔ _
    constructor
    · intro h a ha
      fin_cases a
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
    · intro h
      exact h 0 (by decide)
  · change (max (max (max (v 2) (v 3)) (v 4)) (v 5)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.1.2
      · exact h.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 6 (by decide)⟩
  · change (max (max (max (v 6) (v 7)) (v 8)) (v 9)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1
      · exact h.1.1.1
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨h 0 (by decide), h 3 (by decide)⟩, h 4 (by decide)⟩, h 6 (by decide)⟩
  · change (max (v 7) (v 8)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.2
      · exact h.2
      · exact h.2
    · intro h
      exact ⟨h 0 (by decide), h 4 (by decide)⟩
  · change (max (max (v 10) (v 11)) (v 8)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1
      · exact h.1.1
      · exact h.1.2
      · exact h.1.2
      · exact h.2
      · exact h.2
      · exact h.2
    · intro h
      exact ⟨⟨h 0 (by decide), h 2 (by decide)⟩, h 4 (by decide)⟩
  · change (max (max (max (max (max (v 12) (v 13)) (v 14)) (v 11)) (v 8)) (v 9)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1.1.1
      · exact h.1.1.1.1.2
      · exact h.1.1.1.2
      · exact h.1.1.2
      · exact h.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩, h 6 (by decide)⟩
  · change (max (v 0) (v 1)) + 1 ≤ n ↔ _
    simp only [← max_add_add_right, max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact False.elim ((by decide : ¬ valid 6 0) ha)
      · exact False.elim ((by decide : ¬ valid 6 1) ha)
      · exact False.elim ((by decide : ¬ valid 6 2) ha)
      · exact False.elim ((by decide : ¬ valid 6 3) ha)
      · exact False.elim ((by decide : ¬ valid 6 4) ha)
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨h 5 (by decide), h 6 (by decide)⟩
  · change (v 0) + 1 ≤ n ↔ _
    constructor
    · intro h a ha
      fin_cases a
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
    · intro h
      exact h 0 (by decide)
  · change (v 0) + 1 ≤ n ↔ _
    constructor
    · intro h a ha
      fin_cases a
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
    · intro h
      exact h 0 (by decide)
  · change (max (max (max (max (v 2) (v 3)) (v 4)) (v 0)) (v 1)) + 1 ≤ n ↔ _
    simp only [← max_add_add_right, max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1.1
      · exact h.1.1.1.2
      · exact h.1.1.2
      · exact h.1.1.2
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩
  · change (v 0) + 1 ≤ n ↔ _
    constructor
    · intro h a ha
      fin_cases a
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
    · intro h
      exact h 0 (by decide)
  · change (v 0) + 1 ≤ n ↔ _
    constructor
    · intro h a ha
      fin_cases a
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
    · intro h
      exact h 0 (by decide)
  · change (max (max (max (max (v 6) (v 7)) (v 8)) (v 0)) (v 1)) + 1 ≤ n ↔ _
    simp only [← max_add_add_right, max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1.1
      · exact h.1.1.1.1
      · exact h.1.1.1.1
      · exact h.1.1.1.2
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨⟨h 0 (by decide), h 3 (by decide)⟩, h 4 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩
  · change (max (max (max (v 7) (v 8)) (v 0)) (v 15)) + 1 ≤ n ↔ _
    simp only [← max_add_add_right, max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1
      · exact h.1.1.1
      · exact h.1.1.1
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨h 0 (by decide), h 4 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩
  · change (max (max (max (max (v 10) (v 11)) (v 8)) (v 0)) (v 15)) + 1 ≤ n ↔ _
    simp only [← max_add_add_right, max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1.1.1.1
      · exact h.1.1.1.1
      · exact h.1.1.1.2
      · exact h.1.1.1.2
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    · intro h
      exact ⟨⟨⟨⟨h 0 (by decide), h 2 (by decide)⟩, h 4 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩
  · change (max (v 3) (v 4)) ≤ n ↔ _
    simp only [max_le_iff]
    constructor
    · intro h a ha
      fin_cases a
      · exact h.1
      · exact h.1
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
    · intro h
      exact ⟨h 0 (by decide), h 2 (by decide)⟩

end IntervalCertificates.Pentagons.Projection
