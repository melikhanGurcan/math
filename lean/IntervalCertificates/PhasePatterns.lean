import IntervalCertificates.PhaseAnchor
import IntervalCertificates.PhaseProbes

namespace IntervalCertificates.Acoustic.Phase
noncomputable section
open Finset

def phasePoint (u : ℝ) : Fin 4 → ℝ := ![-(1/2),-(1/2)+u,1/2-u,1/2]

def Profile (Q : ℝ → ℤ) (a u : ℝ) :=
  ∃ w : Fin 3, hi Q a = lo Q a + w.val ∧ (w = 2 → lo Q a % 2 = 0) ∧
    ∀ i, inc Q (phasePoint u i) a = lo Q a + pattern w i

variable {I : Type} {Q : ℝ → ℤ} (h : Nearest Q)
include h

theorem interior (x : ℝ) (i : ℤ) (l : (i:ℝ)-1/2 < x) (u : x < (i:ℝ)+1/2) :
    Q x = i :=
  uniquePoint ⟨h.err x,h.tie x⟩ (show Choice x i from by
    have z : |(i:ℝ)-x| < 1/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact ⟨z.le,fun f => (z.ne f).elim⟩)

theorem profileOf (a u : ℝ) (pos : 0 < u) (small : u < 1/2) (w : Fin 3)
    (high : hi Q a = lo Q a + w.val) (even : w = 2 → lo Q a % 2 = 0)
    (x : Q (a+(-(1/2)+u)) = lo Q a + pattern w 1)
    (y : Q (a+(1/2-u)) = lo Q a + pattern w 2) : Profile Q a u := by
  refine ⟨w,high,even,fun i => ?_⟩
  have z : Q (phasePoint u i) = 0 := by
    apply inside h
    all_goals fin_cases i <;> norm_num [phasePoint] <;> linarith
  rw [inc,z,sub_zero]
  fin_cases i
  · change Q (a+ -(1/2)) = lo Q a + 0
    rw [add_zero,← sub_eq_add_neg]
    rfl
  · exact x
  · exact y
  · exact high

theorem patternAt (a : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ → Profile Q a u := by
  let l := lo Q a
  have b : -(1/2) ≤ (l:ℝ)-(a-1/2) ∧ (l:ℝ)-(a-1/2) ≤ 1/2 :=
    abs_le.mp (h.err _)
  by_cases zero : a = (l:ℝ)
  · obtain ⟨j,e⟩ := evenAt h (a-1/2) (Or.inl (by change (l:ℝ) - _ = _;linarith))
    change l = j+j at e
    have t : (l:ℝ) = (j:ℝ) + j := by exact_mod_cast e
    refine ⟨1/2,by norm_num,fun u pos lt => profileOf h a u pos lt 0 ?_ (by intro eq; contradiction) ?_ ?_⟩
    · change Q (a+1/2) = l + 0
      rw [add_zero,e]
      exact atEven h _ _ (abs_le.mpr ⟨by linarith,by linarith⟩)
    · change _ = l + 0
      rw [add_zero]
      exact interior h _ _ (by linarith) (by linarith)
    · change _ = l + 0
      rw [add_zero]
      exact interior h _ _ (by linarith) (by linarith)
  by_cases one : a = (l:ℝ)+1
  · obtain ⟨j,e⟩ := evenAt h (a-1/2) (Or.inr (by change _ - (l:ℝ) = _;linarith))
    change l = j+j at e
    have t : (l:ℝ) = (j:ℝ) + j := by exact_mod_cast e
    refine ⟨1/2,by norm_num,fun u pos lt => profileOf h a u pos lt 2 ?_ ?_ ?_ ?_⟩
    · change Q (a+1/2) = l + 2
      rw [show l+2 = (j+1)+(j+1) by omega]
      apply atEven h
      push_cast
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change _ → l % 2 = 0
      omega
    · change _ = l + 1
      apply interior h <;> push_cast <;> linarith
    · change _ = l + 1
      apply interior h <;> push_cast <;> linarith
  have x : (l:ℝ) < a := lt_of_le_of_ne (by linarith) (Ne.symm zero)
  have y : a < (l:ℝ)+1 := lt_of_le_of_ne (by linarith) one
  refine ⟨min (1/2) (min (a-l) ((l:ℝ)+1-a)),?_,fun u pos lt => ?_⟩
  · exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  obtain ⟨r,s⟩ := lt_min_iff.mp lt
  obtain ⟨v,d⟩ := lt_min_iff.mp s
  refine profileOf h a u pos r 1 ?_ (by intro eq; contradiction) ?_ ?_
  · change Q (a+1/2) = l + 1
    apply interior h <;> push_cast <;> linarith
  · change _ = l + 0
    rw [add_zero]
    apply interior h <;> linarith
  · change _ = l + 1
    apply interior h <;> push_cast <;> linarith

theorem patternFamily (S : Finset I) (p : I → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ → ∀ i ∈ S, Profile Q (p i) u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha,fa⟩ := ih
    obtain ⟨b,hb,fb⟩ := patternAt h (p i)
    refine ⟨min a b,lt_min ha hb,fun u hu lu j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|e
    · exact fb u hu (lt_min_iff.mp lu).2
    · exact fa u hu (lt_min_iff.mp lu).1 j e

end
end IntervalCertificates.Acoustic.Phase
