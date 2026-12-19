import IntervalCertificates.Pairs
import IntervalCertificates.Segments
import IntervalCertificates.LeftCells
import IntervalCertificates.RightCells
import IntervalCertificates.Extreme
import IntervalCertificates.Exceptional

/- Multiplicity of the shortest normalized certificates. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def fiveShifts (t : ℝ) : Prop :=
  t = -45 ∨ t = -50/3 ∨ t = -340/27 ∨ t = -61/15 ∨ t = 263/5

def singleton (t r : ℝ) (k : ℕ) := ∃! u, reaches t r u ∧ rowMass u = k

private theorem fromFixed {t r : ℝ} {k : ℕ} {v : Fin 26 → ℝ}
    (h : sharedAt t r k) (f : ∀ u, reaches t r u → u = v) : singleton t r k := by
  obtain ⟨w,hw,hs⟩ := h.2.1
  exact ⟨w,⟨hw,hs⟩,fun u hu => (f _ hu.1).trans (f _ hw).symm⟩

private theorem move {t r p : ℝ} {k n : ℕ} (h : sharedAt t r k) (q : sharedAt t p n)
    (hs : singleton t p n ↔ ¬fiveShifts t) :
    singleton t r k ↔ ¬fiveShifts t := by
  obtain ⟨rfl,rfl⟩ := sharedUnique h q
  exact hs

theorem uniqueKnot10 : singleton (64/3) 3 5 := Exceptional.uniqueShortest

theorem uniqueOffFive {t r : ℝ} {k : ℕ} (h : sharedAt t r k) :
    singleton t r k ↔ ¬fiveShifts t := by
  rcases lt_trichotomy t (-45) with lt|eq|h0
  · apply move h (cell0 t lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    rw [show ((-1)*t + (-35)) = -t-35 by ring]
    exact uniqueRayLeft t lt
  · subst t
    apply move h knot0
    norm_num [fiveShifts]
    exact uniqueKnot0
  rcases lt_trichotomy t (-27) with lt|eq|h1
  · apply move h (cell1 t h0 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h0]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell1 t h0 lt) (fixed1 t h0 lt)
  · subst t
    apply move h knot1
    norm_num [fiveShifts]
    exact uniqueKnot1
  rcases lt_trichotomy t (-50/3) with lt|eq|h2
  · apply move h (cell2 t h1 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h1]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell2 t h1 lt) (fixed2 t h1 lt)
  · subst t
    apply move h knot2
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot2
  rcases lt_trichotomy t (-340/27) with lt|eq|h3
  · apply move h (cell3 t h2 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h2]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell3 t h2 lt) (fixed3 t h2 lt)
  · subst t
    apply move h knot3
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot3
  rcases lt_trichotomy t (-21/2) with lt|eq|h4
  · apply move h (cell4 t h3 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h3]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell4 t h3 lt) (fixed4 t h3 lt)
  · subst t
    apply move h knot4
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot4
  rcases lt_trichotomy t (-14/3) with lt|eq|h5
  · apply move h (cell5 t h4 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h4]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell5 t h4 lt) (fixed5 t h4 lt)
  · subst t
    apply move h knot5
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot5
  rcases lt_trichotomy t (-61/15) with lt|eq|h6
  · apply move h (cell6 t h5 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h5]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell6 t h5 lt) (fixed6 t h5 lt)
  · subst t
    apply move h knot6
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot6
  rcases lt_trichotomy t (-23/6) with lt|eq|h7
  · apply move h (cell7 t h6 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h6]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell7 t h6 lt) (fixed7 t h6 lt)
  · subst t
    apply move h knot7
    norm_num [fiveShifts]
    simpa only [neg_div, singleton, reaches] using uniqueKnot7
  rcases lt_trichotomy t (20/3) with lt|eq|h8
  · apply move h (cell8 t h7 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h7]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell8 t h7 lt) (fixed8 t h7 lt)
  · subst t
    apply move h knot8
    norm_num [fiveShifts]
    exact uniqueKnot8
  rcases lt_trichotomy t (39/2) with lt|eq|h9
  · apply move h (cell9 t h8 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h8]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell9 t h8 lt) (fixed9 t h8 lt)
  · subst t
    apply move h knot9
    norm_num [fiveShifts]
    exact uniqueKnot9
  rcases lt_trichotomy t (64/3) with lt|eq|h10
  · apply move h (cell10 t h9 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h9]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell10 t h9 lt) (fixed10 t h9 lt)
  · subst t
    apply move h knot10
    norm_num [fiveShifts]
    exact uniqueKnot10
  rcases lt_trichotomy t (229/8) with lt|eq|h11
  · apply move h (cell11 t h10 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h10]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell11 t h10 lt) (fixed11 t h10 lt)
  · subst t
    apply move h knot11
    norm_num [fiveShifts]
    exact uniqueKnot11
  rcases lt_trichotomy t (263/5) with lt|eq|h12
  · apply move h (cell12 t h11 lt)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,lt,h11]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    exact fromFixed (cell12 t h11 lt) (fixed12 t h11 lt)
  · subst t
    apply move h knot12
    norm_num [fiveShifts]
    exact uniqueKnot12
  · apply move h (cell13 t h12)
    have neg : ¬fiveShifts t := by
      rintro (z|z|z|z|z) <;> linarith only [z,h12]
    refine ⟨fun _ => neg, fun _ => ?_⟩
    rw [show ((1)*t + (-41)) = t-41 by ring]
    exact uniqueRayRight t h12


def exactlyTwo (t r : ℝ) (k : ℕ) : Prop :=
  ∃ v w : Fin 26 → ℝ, v ≠ w ∧ ∀ u, reaches t r u ∧ rowMass u = k ↔ u = v ∨ u = w

private theorem shiftPair {t r p : ℝ} {k n : ℕ} (h : sharedAt t r k)
    (q : sharedAt t p n) (pair : exactlyTwo t p n) : exactlyTwo t r k := by
  obtain ⟨rfl,rfl⟩ := sharedUnique h q
  exact pair

theorem twoAtFive {t r : ℝ} {k : ℕ} (h : sharedAt t r k) :
    exactlyTwo t r k ↔ fiveShifts t := by
  constructor
  · rintro ⟨v,w,ne,all⟩
    by_contra n
    have uniq := (uniqueOffFive h).mpr n
    exact ne (ExistsUnique.unique uniq ((all v).mpr (Or.inl rfl))
      ((all w).mpr (Or.inr rfl)))
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · apply shiftPair h knot0
      exact ⟨_,_,LeftExtreme.exhibits.2.2.1,LeftExtreme.shortest⟩
    · exact shiftPair h knot2 pairKnot2
    · exact shiftPair h knot3 pairKnot3
    · exact shiftPair h knot6 pairKnot6
    · apply shiftPair h knot12
      exact ⟨_,_,RightExtreme.exhibits.2.2.1,RightExtreme.shortest⟩

theorem allCounts (t : ℝ) :
    (singleton t (profile t).1 (profile t).2 ↔ ¬fiveShifts t) ∧
    (exactlyTwo t (profile t).1 (profile t).2 ↔ fiveShifts t) :=
  ⟨uniqueOffFive (wholeLine t), twoAtFive (wholeLine t)⟩
end
end IntervalCertificates.Axis
