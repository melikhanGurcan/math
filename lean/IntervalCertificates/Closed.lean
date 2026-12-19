import IntervalCertificates.Complete
import IntervalCertificates.Slice

/- The strict-slack description of the interior does not extend to
   the endpoints.  The exact optimal-value statement does. -/
namespace IntervalCertificates.Room
open scoped Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

theorem togetherValue (t : ℝ) : val (together t) = 47/17 := by
  norm_num [val,together]

theorem closedWitness (t : ℝ) (lo : -168/17 ≤ t) (hi : t ≤ 540/17) :
    Optimal (realRows sharedRows) (rhs (together t)) (castVec sharedW) (47/17) (moved t) := by
  apply acceptSound (l := combo (1/17) 0)
  refine ⟨⟨by norm_num,?_⟩,Or.inr ?_⟩
  · intro i
    fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,together] <;> linarith
  · have hd := comboDual (together t) (1/17) 0 (by norm_num) le_rfl (by norm_num) (zero_mul _)
    rw [togetherValue] at hd
    exact hd

def leftAlt : Fin 26 → ℝ :=
  ![4/43,0,0,0,1/43,0,0,5/43,0,0,0,0,6/43,0,0,0,0,0,0,10/43,0,0,0,1/43,0,0]

def rightAlt : Fin 26 → ℝ :=
  ![1/18,0,0,0,0,1/18,0,0,0,0,0,0,1/18,0,0,2/18,1/18,0,0,2/18,2/18,0,0,0,0,0]

theorem leftBound (t : ℝ) :
    matchingDual (realRows sharedRows) (rhs (together t)) (castVec sharedW)
      (47/17 + (-168/17 - t)/43) leftAlt := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [leftAlt]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,leftAlt,realRows,castVec,sharedRows]
  · norm_num [dot,Fin.sum_univ_succ,leftAlt,castVec,sharedW]
  · norm_num [dot,Fin.sum_univ_succ,leftAlt,rhs,together]
    ring

theorem rightBound (t : ℝ) :
    matchingDual (realRows sharedRows) (rhs (together t)) (castVec sharedW)
      (47/17 + (t - 540/17)/18) rightAlt := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [rightAlt]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,rightAlt,realRows,castVec,sharedRows]
  · norm_num [dot,Fin.sum_univ_succ,rightAlt,castVec,sharedW]
  · norm_num [dot,Fin.sum_univ_succ,rightAlt,rhs,together]
    ring

theorem slopeBounds (t r : ℝ) (x : Fin 6 → ℝ)
    (hx : Feasible (realRows sharedRows) (rhs (together t)) (castVec sharedW) r x) :
    47/17 ≤ r ∧ 47/17 + (-168/17 - t)/43 ≤ r ∧ 47/17 + (t - 540/17)/18 ≤ r := by
  have hu := comboDual (together t) (1/17) 0 (by norm_num) le_rfl (by norm_num) (zero_mul _)
  rw [togetherValue] at hu
  have hl := leftBound t
  have hr := rightBound t
  exact ⟨hu.2.2.ge.trans (lowerBound hu.1 hu.2.1 hx),
         hl.2.2.ge.trans (lowerBound hl.1 hl.2.1 hx),
         hr.2.2.ge.trans (lowerBound hr.1 hr.2.1 hx)⟩

theorem optimalClosedSlice (t : ℝ) :
    (∃ x, Optimal (realRows sharedRows) (rhs (together t)) (castVec sharedW) (47/17) x) ↔
      -168/17 ≤ t ∧ t ≤ 540/17 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,hl,hr⟩ := slopeBounds _ _ _ hx.1
    constructor <;> linarith
  · exact fun h => ⟨moved t, closedWitness t h.1 h.2⟩

theorem leftAttains : attains (together (-168/17)) leftAlt := by
  unfold attains
  rw [togetherValue]
  simpa using leftBound (-168/17)

theorem rightAttains : attains (together (540/17)) rightAlt := by
  unfold attains
  rw [togetherValue]
  simpa using rightBound (540/17)

/-- Among the shifts with optimal radius 47/17, exactly the interior shifts
    have a unique normalized optimal multiplier. -/
theorem optimalAndUnique (t : ℝ) :
    ((∃ x, Optimal (realRows sharedRows) (rhs (together t)) (castVec sharedW) (47/17) x)
      ∧ (∃! u, attains (together t) u)) ↔ -168/17 < t ∧ t < 540/17 := by
  rw [optimalClosedSlice]
  constructor
  · rintro ⟨⟨lo,hi⟩,u,_,hu⟩
    have hc := hu _ (comboDual (together t) (1/17) 0 (by norm_num) le_rfl (by norm_num) (zero_mul _))
    constructor
    · apply lt_of_le_of_ne lo
      intro he
      subst t
      have h := congrFun (hc.trans (hu _ leftAttains).symm) 4
      change (0 : ℝ) = 1/43 at h
      norm_num at h
    · apply lt_of_le_of_ne hi
      intro he
      subst t
      have h := congrFun (hc.trans (hu _ rightAttains).symm) 5
      change (0 : ℝ) = 1/18 at h
      norm_num at h
  · exact fun h => ⟨⟨h.1.le,h.2.le⟩, sliceUnique t h.1 h.2⟩

end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.slopeBounds
#print axioms IntervalCertificates.Room.optimalClosedSlice
#print axioms IntervalCertificates.Room.optimalAndUnique
