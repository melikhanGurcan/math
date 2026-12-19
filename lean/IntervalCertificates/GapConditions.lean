import IntervalCertificates.GapProjection
import IntervalCertificates.PrefixBarrier

/-! A projection criterion with three completely free real slopes.
The two barriers use only strict inequalities at positions 0, 1, 4, 5. -/
namespace IntervalCertificates.Pentagons.Gap
noncomputable section
open Finset

def guarded (t : Fin 7 → ℝ) : Prop :=
  t 0 < 0 ∧ t 1 < -1 ∧ t 4 < 0 ∧ t 5 < -1

def allowed (t : Fin 7 → ℝ) (n : ℕ) : Prop :=
  (n = 1 ∧ -1 ≤ t 6 ∧ t 6 ≤ 1) ∨
  (n = 2 ∧ t 3 = 1 ∧ -1 < t 6) ∨
  (n = 3 ∧ -1 ≤ t 2 ∧ 1 < t 3 ∧ -1 < t 6)

variable {t : Fin 7 → ℝ} {u : Weights 7}

private theorem lastPositive (h : NormalAt t u) (a : u (A 6) = 0) :
    0 < u (E 6) := by
  have l : LinkAt (t 6) (u (A 6)) (u (B 6)) (u (A 7)) (u (B 7)) (u (E 6)) := h.2.1 6
  by_contra bad
  have e := le_antisymm (le_of_not_gt bad) (h.1 (E 6))
  rw [e] at l
  have zero : pairMass u 7 = 0 := by
    unfold pairMass
    linarith only [l.1,l.2,a,h.1 (B 6),h.1 (A 7)]
  obtain ⟨pairs,ex⟩ := vanishedPrefix h zero
  obtain ⟨r,hr⟩ := normalRowsNonemptyAt h
  have hz : u r = 0 := by
    rcases r with i | i | i
    · exact (pairs i (Fin.le_last i)).1
    · exact (pairs i (Fin.le_last i)).2
    · exact ex i (Fin.le_last _)
  exact (ne_of_gt (mem_filter.mp hr).2) hz

/-- Only three explicitly labelled extra-row sets are possible.
The displayed parameter conditions will also be sufficient. -/
theorem patterns (g : guarded t) (h : NormalAt t u) :
    (extras (rows u) = {6} ∧ -1 ≤ t 6 ∧ t 6 ≤ 1) ∨
    (extras (rows u) = {3,6} ∧ t 3 = 1 ∧ -1 < t 6) ∨
    (extras (rows u) = {2,3,6} ∧ -1 ≤ t 2 ∧ 1 < t 3 ∧ -1 < t 6) := by
  obtain ⟨g0,g1,g4,g5⟩ := g
  obtain ⟨_,a2,e0,e1,_,_,_⟩ :=
    barrier g0 g1 (h.1 _) (h.1 _) (h.1 _) (h.1 _) (h.2.1 0) (h.2.1 1)
  obtain ⟨b4,a6,e4,e5,_,_,b6⟩ :=
    barrier g4 g5 (h.1 _) (h.1 _) (h.1 _) (h.1 _) (h.2.1 4) (h.2.1 5)
  change u (A 2) = 0 at a2
  change u (B 4) = 0 at b4
  change u (A 6) = 0 at a6
  change u (B 6) = u (A 4) at b6
  have l2 : LinkAt (t 2) (u (A 2)) (u (B 2)) (u (A 3)) (u (B 3)) (u (E 2)) := h.2.1 2
  have l3 : LinkAt (t 3) (u (A 3)) (u (B 3)) (u (A 4)) (u (B 4)) (u (E 3)) := h.2.1 3
  have l6 : LinkAt (t 6) (u (A 6)) (u (B 6)) (u (A 7)) (u (B 7)) (u (E 6)) := h.2.1 6
  have f := lastPositive h a6
  have c2 : (1+t 2) * u (E 2) = u (B 2) + 2*u (A 3) := by
    linarith only [l2.1,l2.2,a2]
  have c3 : (t 3-1) * u (E 3) = u (A 3) + 3*u (B 3) := by
    linarith only [l3.1,l3.2,b4]
  have c6 : (1+t 6) * u (E 6) = u (A 4) + 2*u (A 7) := by
    linarith only [l6.1,l6.2,a6,b6]
  have hi : 0 < u (E 3) → -1 < t 6 := by
    intro e
    by_contra! k
    have a := mul_nonpos_of_nonpos_of_nonneg (show 1+t 6 ≤ 0 by linarith) f.le
    linarith only [a,c6,l3.1,b4,e,h.1 (A 3),h.1 (B 3),h.1 (A 7)]
  have tZero : u (E 2) = 0 → u (A 3) + u (B 3) = 0 := by
    intro e
    rw [e,mul_zero] at c2
    linarith only [c2,l2.1,a2,e,h.1 (B 2),h.1 (A 3)]
  have m (i : Fin 7) : i ∈ extras (rows u) ↔ 0 < u (E i) := by simp [extras,rows]
  have parts (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    fin_cases i <;> decide
  rcases (h.1 (E 2)).eq_or_lt with e|e
  · have e2 := e.symm
    have z := tZero e2
    rcases (h.1 (E 3)).eq_or_lt with d|d
    · have e3 := d.symm
      have zero : u (A 4) = 0 := by linarith only [l3.1,z,b4,e3]
      refine Or.inl ⟨?_,?_,?_⟩
      · ext i
        rw [m]
        rcases parts i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [e0,e1,e2,e3,e4,e5,f] <;> decide
      · by_contra! k
        have a := mul_neg_of_neg_of_pos (show 1+t 6 < 0 by linarith) f
        linarith only [c6,zero,a,h.1 (A 7)]
      · by_contra! k
        have a := mul_neg_of_neg_of_pos (show 1-t 6 < 0 by linarith) f
        linarith only [l6.1,l6.2,b6,a6,zero,a,h.1 (B 7)]
    · refine Or.inr (Or.inl ⟨?_,?_,hi d⟩)
      · ext i
        rw [m]
        rcases parts i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [e0,e1,e2,d,e4,e5,f] <;> decide
      · have k : (t 3-1) * u (E 3) = 0 := by
          linarith only [z,c3,h.1 (A 3),h.1 (B 3)]
        exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right d.ne')
  · have z : 0 < u (A 3)+3*u (B 3) := by
      linarith only [e,l2.1,a2,h.1 (B 2),h.1 (B 3)]
    have d : 0 < u (E 3) := lt_of_le_of_ne (h.1 _) (by
      intro k
      rw [← k,mul_zero] at c3
      linarith only [z,c3])
    refine Or.inr (Or.inr ⟨?_,?_,?_,hi d⟩)
    · ext i
      rw [m]
      rcases parts i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [e0,e1,e,d,e4,e5,f] <;> decide
    · by_contra! k
      have a := mul_neg_of_neg_of_pos (show 1+t 2 < 0 by linarith) e
      linarith only [a,c2,h.1 (B 2),h.1 (A 3)]
    · by_contra! k
      have a := mul_nonpos_of_nonpos_of_nonneg (show t 3 - 1 ≤ 0 by linarith) d.le
      linarith only [a,c3,z]

theorem necessary (g : guarded t) (h : NormalAt t u) :
    allowed t (extras (rows u)).card := by
  rcases patterns g h with ⟨e,k⟩ | ⟨e,k⟩ | ⟨e,k⟩ <;> rw [e]
  · exact Or.inl ⟨by decide,k⟩
  · exact Or.inr (Or.inl ⟨by decide,k⟩)
  · exact Or.inr (Or.inr ⟨by decide,k⟩)
end
end IntervalCertificates.Pentagons.Gap
