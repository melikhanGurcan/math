import IntervalCertificates.UncertainDelay

/-! Exact response to a simultaneous displacement of two side intervals.
Parameterize the closed delay segment by its unperturbed radius r, so
the original delay parameter is t = 10*r - 5. Coordinates are zero-based. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def center (r : ℝ) : Fin 6 → ℝ :=
  ![118/27 - 89*r/9, 170/27 - 109*r/9, 155/27 - 97*r/9, -5, 2*r - 4/3, 44*r/9 - 109/27]

/-- The center is exactly the chord used in the conditioning theorem. -/
theorem centerChord (r : ℝ) :
    center r = mix ((r-7/60)/(7/6-7/60)) (castVec sliceLeft) (castVec sliceRight) := by
  funext j
  fin_cases j <;> norm_num [center,mix,castVec,sliceLeft,sliceRight] <;> ring

def leftEdge (r d a l : ℝ) : Fin 6 → ℝ :=
  ![center r 0 - d - a, 0, center r 2 + d, 0, 0, center r 5 - l]

def rightEdge (r d b h : ℝ) : Fin 6 → ℝ :=
  ![center r 0 - d, 0, center r 2 + d + b, 0, 0, center r 5 + h]

def shifted (r d a b l h s : ℝ) (y : Fin 6 → ℝ) : Prop :=
  admissible (10*r-5) s (leftEdge r d a l) (rightEdge r d b h) y

def excess (r d h : ℝ) : ℝ := max (d/3) (max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7))

def offset (r d h : ℝ) : ℝ := min (min h (2*r)) (max 0 (2*(d-3*r)/9))

def displaced (r d p z : ℝ) : Fin 6 → ℝ :=
  let u := d-3*p-z
  ![center r 0 - d, center r 1 - 3*u - z, center r 2 + d,
    center r 3, center r 4 + u, center r 5 + z]

variable {r d a b l h s : ℝ} {y : Fin 6 → ℝ}

/-- The first original row gives the upper limit for displacement. -/
theorem displacementLimit (hy : shifted r d a b l h s y) : d ≤ center r 0 + 10 := by
  have e := (hy.2 0 (Or.inl rfl)).2
  change y 0 ≤ center r 0 - d at e
  have z := hy.1.2 ⟨0,by decide⟩
  norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,sharedB] at z
  simp +decide at z
  linarith

/-- The three bounds use rows (6,23,24), (6,18,24) and (6,17,18,24)
    respectively, together with the relevant interval inequalities. -/
theorem displacedLower (hy : shifted r d a b l h s y) : r + excess r d h ≤ s := by
  have m := (hy.2 0 (Or.inl rfl)).2
  have n := (hy.2 2 (Or.inr (Or.inl rfl))).1
  have k := (hy.2 5 (Or.inr (Or.inr rfl))).2
  change y 0 ≤ center r 0 - d at m
  change center r 2 + d ≤ y 2 at n
  change y 5 ≤ center r 5 + h at k
  have e₆ := hy.1.2 ⟨6,by decide⟩
  have e₁₇ := hy.1.2 ⟨17,by decide⟩
  have e₁₈ := hy.1.2 ⟨18,by decide⟩
  have e₂₃ := hy.1.2 ⟨23,by decide⟩
  have e₂₄ := hy.1.2 ⟨24,by decide⟩
  norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,sharedB,
    center] at m n k e₆ e₁₇ e₁₈ e₂₃ e₂₄
  try simp +decide at m n k e₆ e₁₇ e₁₈ e₂₃ e₂₄
  rw [add_comm, ← le_sub_iff_add_le, excess]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [m,n,e₆,e₂₃,e₂₄]
  · linarith only [m,k,e₆,e₁₈,e₂₄]
  · linarith only [m,n,e₆,e₁₇,e₁₈,e₂₄]

private theorem initialShift (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 ≤ d)
    (lim : d ≤ center r 0 + 10) (near : d ≤ 3*r) :
    Feasible (realRows sharedRows) (sharedRhs (10*r-5)) (castVec sharedW)
      (r+d/3) (displaced r d (d/3) 0) := by
  constructor
  · linarith
  norm_num [center] at lim
  intro i
  fin_cases i <;>
    norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,sharedB,
      displaced,center] <;> (try simp +decide) <;> linarith

private theorem laterShift {z : ℝ} (lo : 7/60 ≤ r) (hi : r ≤ 7/6)
    (lim : d ≤ center r 0 + 10) (hz : 0 ≤ z) (cap : z ≤ 2*r) (rise : 9*z ≤ 2*(d-3*r)) :
    Feasible (realRows sharedRows) (sharedRhs (10*r-5)) (castVec sharedW)
      (r+(3*d-3*z-2*r)/7) (displaced r d ((3*d-3*z-2*r)/7) z) := by
  constructor
  · linarith
  norm_num [center] at lim
  intro i
  fin_cases i <;>
    norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,sharedB,
      displaced,center] <;> (try simp +decide) <;> linarith

private theorem farExcess (far : 3*r ≤ d) :
    excess r d h = (3*d - 3*offset r d h - 2*r)/7 := by
  rw [offset, max_eq_right (by linarith : (0:ℝ) ≤ 2*(d-3*r)/9)]
  have z := min_le_left (min h (2*r)) (2*(d-3*r)/9)
  have f := min_le_right (min h (2*r)) (2*(d-3*r)/9)
  have zh := z.trans (min_le_left _ _)
  have zr := z.trans (min_le_right _ _)
  unfold excess
  apply le_antisymm
  · exact max_le (by linarith only [f]) (max_le (by linarith only [zh]) (by linarith only [zr]))
  · have m := le_max_left (d/3) (max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7))
    have n := le_trans (le_max_left _ _) (le_max_right (d/3)
      (max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7)))
    have k := le_trans (le_max_right _ _) (le_max_right (d/3)
      (max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7)))
    rcases le_total (min h (2*r)) (2*(d-3*r)/9) with a|a
    · rw [min_eq_left a]
      rcases le_total h (2*r) with b|b
      · rw [min_eq_left b]
        exact n
      · rw [min_eq_right b]
        linarith only [k]
    · rw [min_eq_right a]
      linarith only [m]

theorem displacedWitness (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10) :
    shifted r d a b l h (r + excess r d h) (displaced r d (excess r d h) (offset r d h)) := by
  have hz : 0 ≤ offset r d h :=
    le_min (le_min hh (by linarith)) (le_max_left _ _)
  have cap : offset r d h ≤ min h (2*r) := min_le_left _ _
  have zh := cap.trans (min_le_left _ _)
  constructor
  · rcases le_total d (3*r) with near|far
    · have ep : excess r d h = d/3 :=
        max_eq_left (max_le (by linarith) (by linarith))
      have ez : offset r d h = 0 := by
        rw [offset,max_eq_left (by linarith : 2*(d-3*r)/9 ≤ 0)]
        exact min_eq_right (le_min hh (by linarith))
      rw [ep,ez]
      exact initialShift lo hi hd lim near
    · have rise : offset r d h ≤ 2*(d-3*r)/9 := by
        rw [offset,max_eq_right (by linarith : (0:ℝ) ≤ 2*(d-3*r)/9)]
        exact min_le_right _ _
      rw [farExcess (h := h) far]
      exact laterShift lo hi lim hz (cap.trans (min_le_right _ _)) (by linarith only [rise])
  · rintro j (rfl|rfl|rfl)
    · change center r 0 - d - a ≤ center r 0 - d ∧ center r 0 - d ≤ center r 0 - d
      exact ⟨sub_le_self _ ha,le_rfl⟩
    · change center r 2 + d ≤ center r 2 + d ∧ center r 2 + d ≤ center r 2 + d + b
      exact ⟨le_rfl,le_add_of_nonneg_right hb⟩
    · change center r 5 - l ≤ center r 5 + offset r d h ∧
        center r 5 + offset r d h ≤ center r 5 + h
      constructor <;> linarith only [hl,hz,zh]

/-- Complete displacement law, including the two endpoints of the delay
    segment, zero side widths and the last feasible displacement. -/
theorem shiftedLaw (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    ((∃ s y, shifted r d a b l h s y) ↔ d ≤ center r 0 + 10) ∧
    (d ≤ center r 0 + 10 →
      shifted r d a b l h (r + excess r d h) (displaced r d (excess r d h) (offset r d h)) ∧
      ∀ s y, shifted r d a b l h s y → r + excess r d h ≤ s) := by
  have w := displacedWitness lo hi hd ha hb hl hh
  exact ⟨⟨fun ⟨_,_,hy⟩ => displacementLimit hy,fun lim => ⟨_,_,w lim⟩⟩,
    fun lim => ⟨w lim,fun _ _ hy => displacedLower hy⟩⟩

/-- Exact feasible set for the radius, including all radii above the
    optimum and every displacement beyond the infeasibility limit. -/
theorem shiftedEpigraph (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    (∃ y, shifted r d a b l h s y) ↔ d ≤ center r 0 + 10 ∧ r + excess r d h ≤ s := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨displacementLimit hy,displacedLower hy⟩
  · rintro ⟨lim,hs⟩
    have w := displacedWitness lo hi hd ha hb hl hh lim
    have hw : ∀ i, 0 ≤ castVec sharedW i := by
      intro i
      fin_cases i <;> norm_num [castVec,sharedW]
    exact ⟨_,feasibleUp w.1 hw hs,w.2⟩

end
end IntervalCertificates.Axis.DelayBox
