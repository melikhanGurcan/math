import IntervalCertificates.SharedCells
import IntervalCertificates.Tight

/-! The two unbounded open cells. Fixed primal witnesses have exactly five
active rows on their respective rays. Complementarity eliminates every
other row, and the remaining equations determine a unique multiplier. -/
namespace IntervalCertificates
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem rayRhsVector (t : ℝ) :
    sharedRhs t = ![10,10,18,18,20,20,5,5,7,7,9,9,-4,4,0,0,-4,4,t-3,3-t,-3,3,0,0,-4,4] := by
  funext i
  fin_cases i <;> simp +decide [sharedRhs,sharedB]

namespace LeftRay

def primal : Fin 6 → ℝ := ![10,10,0,-5,-7,9]

def multiplier : Fin 26 → ℝ :=
  ![0,1,0,0,0,0,1,0,2,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0]

theorem dual (t : ℝ) :
    matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (-t-35) multiplier := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [multiplier]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,multiplier,realRows,castVec,sharedRows]
  · norm_num [dot,Fin.sum_univ_succ,multiplier,castVec,sharedW]
  · norm_num [dot,Fin.sum_univ_succ,multiplier,rayRhsVector]
    ring

theorem mass : rowMass multiplier = 5 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => multiplier i ≠ 0) =
      ({1,6,8,11,18} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [multiplier] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem feasible (t : ℝ) (ht : t ≤ -45) :
    Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) (-t-35) primal := by
  refine ⟨by linarith, ?_⟩
  intro i
  fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,primal,rayRhsVector,dot,Fin.sum_univ_succ] <;> linarith

private theorem tight (t : ℝ) (ht : t < -45) (u : Fin 26 → ℝ)
    (d : matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (-t-35) u) :
    ∀ i : Fin 26, i ∉ ({1,6,8,11,18} : Finset (Fin 26)) → u i = 0 := by
  intro i hi
  apply Room.strictRowZero d (feasible t ht.le)
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,primal,rayRhsVector,
      dot,Fin.sum_univ_succ] <;> linarith)

private def mask (a b c d e : ℝ) : Fin 26 → ℝ :=
  ![0,a,0,0,0,0,b,0,c,0,0,d,0,0,0,0,0,0,e,0,0,0,0,0,0,0]

private theorem balance (a b c d e : ℝ)
    (hc : Cancels (realRows sharedRows) (mask a b c d e))
    (hw : dot (mask a b c d e) (castVec sharedW) = 1) :
    mask a b c d e = multiplier := by
  have h₀ := hc.2 ⟨0,by decide⟩
  have h₃ := hc.2 ⟨3,by decide⟩
  have h₄ := hc.2 ⟨4,by decide⟩
  have h₅ := hc.2 ⟨5,by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h₀ h₃ h₄ h₅
  norm_num [dot,Fin.sum_univ_succ,mask,castVec,sharedW] at hw
  funext i
  fin_cases i <;> norm_num [mask,multiplier] <;> linarith only [h₀,h₃,h₄,h₅,hw]

theorem unique (t : ℝ) (ht : t < -45) (u : Fin 26 → ℝ)
    (d : matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (-t-35) u) :
    u = multiplier := by
  have hz := tight t ht u d
  have H : u = mask (u 1) (u 6) (u 8) (u 11) (u 18) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  have hw := d.2.1
  rw [H] at hc hw
  exact H.trans (balance _ _ _ _ _ hc hw)

end LeftRay

theorem leftRay (t : ℝ) (ht : t < -45) : sharedAt t (-t-35) 5 := by
  have hd := LeftRay.dual t
  refine ⟨⟨_,acceptSound (l := LeftRay.multiplier) ⟨LeftRay.feasible t ht.le,Or.inr hd⟩⟩,
      ⟨_,hd,LeftRay.mass⟩,?_⟩
  intro u du
  rw [LeftRay.unique t ht u du,LeftRay.mass]

namespace RightRay

def primal : Fin 6 → ℝ := ![-10,0,0,5,7,-9]

def multiplier : Fin 26 → ℝ :=
  ![1,0,0,0,0,0,0,1,0,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]

theorem dual (t : ℝ) :
    matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t-41) multiplier := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [multiplier]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,multiplier,realRows,castVec,sharedRows]
  · norm_num [dot,Fin.sum_univ_succ,multiplier,castVec,sharedW]
  · norm_num [dot,Fin.sum_univ_succ,multiplier,rayRhsVector]
    ring

theorem mass : rowMass multiplier = 5 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => multiplier i ≠ 0) =
      ({0,7,9,10,19} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [multiplier] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem feasible (t : ℝ) (ht : 263/5 ≤ t) :
    Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t-41) primal := by
  refine ⟨by linarith, ?_⟩
  intro i
  fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,primal,rayRhsVector,dot,Fin.sum_univ_succ] <;> linarith

private theorem tight (t : ℝ) (ht : 263/5 < t) (u : Fin 26 → ℝ)
    (d : matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t-41) u) :
    ∀ i : Fin 26, i ∉ ({0,7,9,10,19} : Finset (Fin 26)) → u i = 0 := by
  intro i hi
  apply Room.strictRowZero d (feasible t ht.le)
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,primal,rayRhsVector,
      dot,Fin.sum_univ_succ] <;> linarith)

private def mask (a b c d e : ℝ) : Fin 26 → ℝ :=
  ![a,0,0,0,0,0,0,b,0,c,d,0,0,0,0,0,0,0,0,e,0,0,0,0,0,0]

private theorem balance (a b c d e : ℝ)
    (hc : Cancels (realRows sharedRows) (mask a b c d e))
    (hw : dot (mask a b c d e) (castVec sharedW) = 1) :
    mask a b c d e = multiplier := by
  have h₀ := hc.2 ⟨0,by decide⟩
  have h₃ := hc.2 ⟨3,by decide⟩
  have h₄ := hc.2 ⟨4,by decide⟩
  have h₅ := hc.2 ⟨5,by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h₀ h₃ h₄ h₅
  norm_num [dot,Fin.sum_univ_succ,mask,castVec,sharedW] at hw
  funext i
  fin_cases i <;> norm_num [mask,multiplier] <;> linarith only [h₀,h₃,h₄,h₅,hw]

theorem unique (t : ℝ) (ht : 263/5 < t) (u : Fin 26 → ℝ)
    (d : matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t-41) u) :
    u = multiplier := by
  have hz := tight t ht u d
  have H : u = mask (u 0) (u 7) (u 9) (u 10) (u 19) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  have hw := d.2.1
  rw [H] at hc hw
  exact H.trans (balance _ _ _ _ _ hc hw)

end RightRay

theorem rightRay (t : ℝ) (ht : 263/5 < t) : sharedAt t (t-41) 5 := by
  have hd := RightRay.dual t
  refine ⟨⟨_,acceptSound (l := RightRay.multiplier) ⟨RightRay.feasible t ht.le,Or.inr hd⟩⟩,
      ⟨_,hd,RightRay.mass⟩,?_⟩
  intro u du
  rw [RightRay.unique t ht u du,RightRay.mass]

end
end IntervalCertificates
#print axioms IntervalCertificates.leftRay
#print axioms IntervalCertificates.rightRay
#print axioms IntervalCertificates.LeftRay.unique
#print axioms IntervalCertificates.RightRay.unique
