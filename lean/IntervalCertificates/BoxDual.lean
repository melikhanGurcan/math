import IntervalCertificates.ShiftedDelay

/-! Matching multipliers for all three affine pieces of the displacement law.
The formulas for dual feasibility and value hold even outside the parameter
range in which the displaced primal witness is certified. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def cappedRows : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,3/7,0,0,0,0,0,0,0,0,0,0,0,1/7,0,0,0,0,0,2/7,0]

def finalRows : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,1/7,0,0,0,0,0,0,0,0,0,0,1/7,1/7,0,0,0,0,0,1/7,0]

theorem normalizedCapped :
    normalized cappedRows ![3/7,0,0,0,0,3/7] 0 := by
  refine ⟨?_,?_,by simp [side],?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [cappedRows]
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
    decide
  · norm_num [dot,cappedRows,Fin.sum_univ_succ,castVec,sharedW]
  · intro j
    fin_cases j <;> norm_num [columnSum,cappedRows,Fin.sum_univ_succ,realRows,castVec,sharedRows]

theorem normalizedFinal :
    normalized finalRows ![2/7,0,0,0,0,0] ![0,0,1/7,0,0,0] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [finalRows]
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
    decide
  · norm_num [dot,finalRows,Fin.sum_univ_succ,castVec,sharedW]
  · intro j
    fin_cases j <;> norm_num [columnSum,finalRows,Fin.sum_univ_succ,realRows,castVec,sharedRows]

def displacedScore (r d a b l h : ℝ) (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  score (10*r-5) (leftEdge r d a l) (rightEdge r d b h) u p q

variable (r d a b l h : ℝ)

theorem scoreInitial :
    displacedScore r d a b l h (onSlice (1/9) (1/9) 0 (2/9) 0)
      ![2/9,0,0,0,0,0] ![0,0,1/9,0,0,0] = r + d/3 := by
  norm_num [displacedScore,score,dot,Fin.sum_univ_succ,onSlice,
    sharedRhs,sharedB,leftEdge,rightEdge,center]
  try simp +decide
  ring

theorem scoreCapped :
    displacedScore r d a b l h cappedRows ![3/7,0,0,0,0,3/7] 0 =
      r + (3*d-3*h-2*r)/7 := by
  norm_num [displacedScore,score,dot,Fin.sum_univ_succ,cappedRows,
    sharedRhs,sharedB,leftEdge,rightEdge,center]
  try simp +decide
  ring

theorem scoreFinal :
    displacedScore r d a b l h finalRows ![2/7,0,0,0,0,0] ![0,0,1/7,0,0,0] =
      r + (3*d-8*r)/7 := by
  norm_num [displacedScore,score,dot,Fin.sum_univ_succ,finalRows,
    sharedRhs,sharedB,leftEdge,rightEdge,center]
  try simp +decide
  ring

/-- Each term has an explicit normalized certificate, so their maximum
    is attained as a dual score, including when two terms coincide. -/
theorem shiftedDual :
    ∃ u p q, normalized u p q ∧ displacedScore r d a b l h u p q = r + excess r d h := by
  unfold excess
  rcases le_total (max ((3*d-3*h-2*r)/7) ((3*d-8*r)/7)) (d/3) with x|x
  · rw [max_eq_left x]
    exact ⟨_,_,_,normalizedABD,scoreInitial r d a b l h⟩
  · rw [max_eq_right x]
    rcases le_total ((3*d-8*r)/7) ((3*d-3*h-2*r)/7) with y|y
    · rw [max_eq_left y]
      exact ⟨_,_,_,normalizedCapped,scoreCapped r d a b l h⟩
    · rw [max_eq_right y]
      exact ⟨_,_,_,normalizedFinal,scoreFinal r d a b l h⟩

/-- In the feasible regime the supplied primal and dual formulas match,
    and no normalized augmented multiplier can do better. -/
theorem shiftedDualMaximum (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10) :
    (∃ u p q, normalized u p q ∧ displacedScore r d a b l h u p q = r + excess r d h) ∧
    ∀ u p q, normalized u p q → displacedScore r d a b l h u p q ≤ r + excess r d h :=
  ⟨shiftedDual r d a b l h,
    fun _ _ _ hn => lowerBound hn (displacedWitness lo hi hd ha hb hl hh lim)⟩

end
end IntervalCertificates.Axis.DelayBox
