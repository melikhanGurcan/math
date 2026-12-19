import IntervalCertificates.AxisDiagram
import IntervalCertificates.LiftAt

/- A two-coordinate restriction at an optimal witness of the six-coordinate
   delay model. The restriction changes the cancellation conditions. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def sliceRows : Finset (Fin 26) := {6, 23, 16, 24, 19}

def sliceLeft : Fin 6 → ℚ := ![193/60, 293/60, 269/60, -5, -11/10, -52/15]
def sliceRight : Fin 6 → ℚ := ![-43/6, -47/6, -41/6, -5, 1, 5/3]

def rowGap (t r : ℝ) (x : Fin 6 → ℝ) (i : Fin 26) : ℝ :=
  sharedRhs t i + r * castVec sharedW i - dot (realRows sharedRows i) x

private def sliceGapQ (t r : ℚ) (x : Fin 6 → ℚ) (i : Fin 26) : ℚ :=
  sharedB t i + r * sharedW i - dot (sharedRows i) x

private theorem sliceGapCast (t r : ℚ) (x : Fin 6 → ℚ) (i : Fin 26) :
    ((sliceGapQ t r x i : ℚ) : ℝ) = rowGap t r (castVec x) i := by
  unfold sliceGapQ rowGap realRows
  rw [← sharedRhsCast, castDot]
  simp only [castVec, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]

private theorem sliceEndpointsQ : ∀ i : Fin 26,
    0 ≤ sliceGapQ (-23/6) (7/60) sliceLeft i ∧
    0 ≤ sliceGapQ (20/3) (7/6) sliceRight i ∧
    (sliceGapQ (-23/6) (7/60) sliceLeft i + sliceGapQ (20/3) (7/6) sliceRight i = 0
      ↔ i ∈ sliceRows) := by
  decide +kernel

private theorem sliceEndpoints (i : Fin 26) :
    0 ≤ rowGap (-23/6) (7/60) (castVec sliceLeft) i ∧
    0 ≤ rowGap (20/3) (7/6) (castVec sliceRight) i ∧
    (rowGap (-23/6) (7/60) (castVec sliceLeft) i +
      rowGap (20/3) (7/6) (castVec sliceRight) i = 0 ↔ i ∈ sliceRows) := by
  have h : 0 ≤ ((sliceGapQ (-23/6) (7/60) sliceLeft i : ℚ) : ℝ) ∧
      0 ≤ ((sliceGapQ (20/3) (7/6) sliceRight i : ℚ) : ℝ) ∧
      (((sliceGapQ (-23/6) (7/60) sliceLeft i : ℚ) : ℝ) +
      ((sliceGapQ (20/3) (7/6) sliceRight i : ℚ) : ℝ) = 0 ↔ i ∈ sliceRows) := by
    exact_mod_cast sliceEndpointsQ i
  simpa only [sliceGapCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] using h

private theorem sliceMixZero {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < z) (hw : z < 1) :
    0 ≤ (1-z)*a + z*b ∧ ((1-z)*a + z*b = 0 ↔ a + b = 0) := by
  have hw' := sub_pos.mpr hw
  have hp := mul_nonneg hw'.le ha
  have hq := mul_nonneg hz.le hb
  refine ⟨add_nonneg hp hq, ?_⟩
  constructor
  · intro he
    have h₁ : a = 0 := (mul_eq_zero.mp (show (1-z)*a = 0 by linarith)).resolve_left hw'.ne'
    have h₂ : b = 0 := (mul_eq_zero.mp (show z*b = 0 by linarith)).resolve_left hz.ne'
    rw [h₁,h₂,add_zero]
  · intro he
    rw [show a = 0 by linarith, show b = 0 by linarith]
    ring

/-- The active rows at this particular optimal point are exactly the five
    selected rows, uniformly over the entire open real interval. -/
theorem conditioningWitness (t : ℝ) (lo : -23/6 < t) (hi : t < 20/3) :
    ∃ x, Optimal (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t/10+1/2) x ∧
      ∀ i, rowGap t (t/10+1/2) x i = 0 ↔ i ∈ sliceRows := by
  obtain ⟨z,hz,hw,he⟩ := chordParameters lo hi
  let x := mix z (castVec sliceLeft) (castVec sliceRight)
  have hr : (1-z)*(7/60)+z*(7/6) = t/10+1/2 := by linarith only [he]
  have both (i : Fin 26) : 0 ≤ rowGap t (t/10+1/2) x i ∧
      (rowGap t (t/10+1/2) x i = 0 ↔ i ∈ sliceRows) := by
    have e : rowGap t (t/10+1/2) x i =
        (1-z)*rowGap (-23/6) (7/60) (castVec sliceLeft) i +
          z*rowGap (20/3) (7/6) (castVec sliceRight) i := by
      have b : sharedRhs t = mix z (sharedRhs (-23/6)) (sharedRhs (20/3)) :=
        by rw [sharedRhsMix,he]
      unfold rowGap x
      rw [b, ← hr, dotMix]
      unfold mix
      ring
    rw [e]
    obtain ⟨ha,hb,hc⟩ := sliceEndpoints i
    have d := sliceMixZero ha hb hz hw
    exact ⟨d.1,d.2.trans hc⟩
  obtain ⟨_,opt⟩ := (cell8 t lo hi).1
  refine ⟨x,⟨⟨by linarith, fun i => sub_nonneg.mp (both i).1⟩,?_⟩,fun i => (both i).2⟩
  intro r y h
  linarith only [opt.2 r y h]

/-- Requiring exactly these five equalities determines the radius and
    places the delay strictly between the two stated endpoints. -/
theorem conditioningRange (t r : ℝ) :
    (∃ x, Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) r x ∧
      ∀ i, rowGap t r x i = 0 ↔ i ∈ sliceRows) ↔
      -23/6 < t ∧ t < 20/3 ∧ r = t/10+1/2 := by
  constructor
  · rintro ⟨x,h,e⟩
    have pos (i : Fin 26) (hi : i ∉ sliceRows) : 0 < rowGap t r x i :=
      lt_of_le_of_ne (sub_nonneg.mpr (h.2 i)) (Ne.symm (mt (e i).mp hi))
    have a := (e ⟨6, by decide⟩).mpr (by decide)
    have b := (e ⟨23, by decide⟩).mpr (by decide)
    have c := (e ⟨16, by decide⟩).mpr (by decide)
    have d := (e ⟨24, by decide⟩).mpr (by decide)
    have f := (e ⟨19, by decide⟩).mpr (by decide)
    have l₁ := pos ⟨13, by decide⟩ (by decide)
    have l₂ := pos ⟨14, by decide⟩ (by decide)
    have l₃ := pos ⟨21, by decide⟩ (by decide)
    have u₁ := pos ⟨12, by decide⟩ (by decide)
    have u₂ := pos ⟨15, by decide⟩ (by decide)
    have u₃ := pos ⟨20, by decide⟩ (by decide)
    norm_num [rowGap,sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,
      sharedB] at a b c d f l₁ l₂ l₃ u₁ u₂ u₃
    try simp +decide at a b c d f l₁ l₂ l₃ u₁ u₂ u₃
    refine ⟨?_,?_,?_⟩
    · linarith only [a,b,c,d,f,l₁,l₂,l₃]
    · linarith only [a,b,c,d,f,u₁,u₂,u₃]
    · linarith only [b,c,d,f]
  · rintro ⟨lo,hi,rfl⟩
    obtain ⟨x,h,e⟩ := conditioningWitness t lo hi
    exact ⟨x,h.1,e⟩

/-- Weights in the pentagon order A, B, C, D, E. -/
def onSlice (a b c d e : ℝ) : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,c,0,0,e,0,0,0,b,d,0]

def columnSum (u : Fin 26 → ℝ) (j : Fin 6) : ℝ :=
  ∑ i, u i * realRows sharedRows i j

/-- Reflecting the first free coordinate gives the one-block equations.
    No assumption on the sign of the weights is needed for this identity. -/
theorem conditioningNormals (a b c d e : ℝ) :
    (columnSum (onSlice a b c d e) 3 = 0 ∧
     columnSum (onSlice a b c d e) 4 = 0) ↔
    Pentagons.LinkAt 2 a b c d e := by
  rw [show (3 : Fin 6) = ⟨3, by decide⟩ by rfl, show (4 : Fin 6) = ⟨4, by decide⟩ by rfl]
  norm_num [columnSum,onSlice,Fin.sum_univ_succ,realRows,castVec,sharedRows,
    Pentagons.LinkAt]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

/-- The original normalization remains weighted, even after restriction. -/
theorem conditioningWeight (a b c d e : ℝ) :
    dot (onSlice a b c d e) (castVec sharedW) = 3*b + 3*c + 3*d + e := by
  norm_num [dot,onSlice,Fin.sum_univ_succ,castVec,sharedW]
  ring

/-- A normalized triple cancels the two free columns but fails the first
    column of the original six-coordinate problem. -/
theorem conditioningObstruction :
    let u := onSlice (1/7) 0 (2/7) 0 (1/7)
    (∀ i, 0 ≤ u i) ∧ dot u (castVec sharedW) = 1 ∧
    columnSum u 3 = 0 ∧ columnSum u 4 = 0 ∧ ¬ Cancels (realRows sharedRows) u := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [onSlice]
  · rw [conditioningWeight]
    norm_num
  · exact ((conditioningNormals _ _ _ _ _).mpr (by norm_num [Pentagons.LinkAt])).1
  · exact ((conditioningNormals _ _ _ _ _).mpr (by norm_num [Pentagons.LinkAt])).2
  · intro h
    have hz := h.2 0
    norm_num [onSlice,Fin.sum_univ_succ,realRows,castVec,sharedRows] at hz

end
end IntervalCertificates.Axis
