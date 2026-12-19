import IntervalCertificates.AxisDiagram

/- Global minima and the only simultaneous minimizer.
   The parameter ranges over the whole real line. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000

def optimalRanges (t r : ℝ) (k : ℕ) : Prop :=
  7/60 ≤ r ∧ 4 ≤ k ∧
  (r = 7/60 ↔ -61/15 ≤ t ∧ t ≤ -23/6) ∧
  (k = 4 ↔ -23/6 ≤ t ∧ t ≤ 20/3)

private theorem transfer {t r v : ℝ} {k n : ℕ}
    (h : sharedAt t r k) (hv : sharedAt t v n) (g : optimalRanges t v n) :
    optimalRanges t r k := by
  obtain ⟨rfl,rfl⟩ := sharedUnique h hv
  exact g

theorem ranges {t r : ℝ} {k : ℕ} (h : sharedAt t r k) : optimalRanges t r k := by
  rcases lt_trichotomy t (-45) with lt|eq|h0
  · apply transfer h (cell0 t lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot0 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-27) with lt|eq|h1
  · apply transfer h (cell1 t h0 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot1 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-50/3) with lt|eq|h2
  · apply transfer h (cell2 t h1 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot2 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-340/27) with lt|eq|h3
  · apply transfer h (cell3 t h2 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot3 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-21/2) with lt|eq|h4
  · apply transfer h (cell4 t h3 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot4 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-14/3) with lt|eq|h5
  · apply transfer h (cell5 t h4 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot5 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-61/15) with lt|eq|h6
  · apply transfer h (cell6 t h5 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot6 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (-23/6) with lt|eq|h7
  · apply transfer h (cell7 t h6 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot7 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (20/3) with lt|eq|h8
  · apply transfer h (cell8 t h7 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot8 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (39/2) with lt|eq|h9
  · apply transfer h (cell9 t h8 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot9 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (64/3) with lt|eq|h10
  · apply transfer h (cell10 t h9 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot10 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (229/8) with lt|eq|h11
  · apply transfer h (cell11 t h10 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot11 (by norm_num [optimalRanges])
  rcases lt_trichotomy t (263/5) with lt|eq|h12
  · apply transfer h (cell12 t h11 lt)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith
  · subst t
    exact transfer h knot12 (by norm_num [optimalRanges])
  · apply transfer h (cell13 t h12)
    unfold optimalRanges
    norm_num; (repeat' first | constructor | intro) <;> linarith

/-- Only one shift realizes both optima, even though each optimum
    separately is reached throughout a nondegenerate closed interval. -/
theorem jointMinimum (t : ℝ) : sharedAt t (7/60) 4 ↔ t = -23/6 := by
  constructor
  · intro h
    have a := (ranges h).2.2.1.mp rfl
    have b := (ranges h).2.2.2.mp rfl
    exact le_antisymm a.2 b.1
  · intro ht
    subst t
    exact knot7

end
end IntervalCertificates.Axis
