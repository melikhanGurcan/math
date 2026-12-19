import IntervalCertificates.WordCounts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/- The recurrence for a concrete ten-state automaton. The reduction
   from support equivalence to this transition table is a separate finite
   argument in the accompanying calculation. -/
namespace IntervalCertificates.Pentagons.Language
noncomputable section

/-- Input cells run from 0 to 6 in order of increasing slope. -/
def transition : Fin 10 → Fin 7 → Fin 10 :=
  ![![1,2,2,3,3,4,4],
    ![5,2,2,3,3,4,4],
    ![6,6,2,7,3,8,4],
    ![2,2,2,7,7,2,2],
    ![8,2,2,3,3,8,4],
    ![9,2,2,3,3,4,4],
    ![6,6,6,6,6,6,6],
    ![6,6,2,7,7,2,2],
    ![2,2,2,7,3,8,4],
    ![9,2,2,3,3,4,6]]

def accepting : Fin 10 → ℕ := ![1,1,1,0,1,1,0,0,1,1]

def step (v : Fin 10 → ℕ) (i : Fin 10) : ℕ := ∑ c : Fin 7, v (transition i c)

/-- Each letter contributes once, including coincident destinations. -/
def continuations : ℕ → Fin 10 → ℕ :=
  Nat.rec (motive := fun _ => Fin 10 → ℕ) accepting (fun _ a => step a)

theorem next (n : ℕ) : continuations (n+1) = step (continuations n) := rfl

private theorem c0 : continuations 0 = ![1,1,1,0,1,1,0,0,1,1] := rfl

private theorem c1 : continuations 1 = ![5,5,3,5,5,5,0,3,5,4] := by
  rw [show 1 = 0+1 by rfl,next,c0]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c2 : continuations 2 = ![31,31,21,21,31,30,0,15,27,25] := by
  rw [show 2 = 1+1 by rfl,next,c1]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c3 : continuations 3 = ![177,176,115,135,169,171,0,93,157,140] := by
  rw [show 3 = 2+1 by rfl,next,c2]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c4 : continuations 4 = ![1014,1009,669,761,983,978,0,531,899,809] := by
  rw [show 4 = 3+1 by rfl,next,c3]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c5 : continuations 5 = ![5835,5804,3843,4407,5641,5635,0,3069,5181,4652] := by
  rw [show 5 = 4+1 by rfl,next,c4]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c6 : continuations 6 = ![33586,33417,22141,25353,32503,32434,0,17667,29827,26793] := by
  rw [show 6 = 5+1 by rfl,next,c5]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c7 : continuations 7 = ![193411,192428,127491,146039,187145,186787,0,101757,171773,154284] := by
  rw [show 7 = 6+1 by rfl,next,c6]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide

private theorem c8 : continuations 8 = ![1113778,1108137,734205,840969,1077751,1075634,0,585987,989187,888489] := by
  rw [show 8 = 7+1 by rfl,next,c7]
  funext i
  fin_cases i <;> simp only [step,Fin.sum_univ_succ] <;> decide


theorem initial :
    (continuations 0 0, continuations 1 0, continuations 2 0, continuations 3 0,
     continuations 4 0, continuations 5 0, continuations 6 0, continuations 7 0) =
    (1, 5, 31, 177, 1014, 5835, 33586, 193411) := by
  rw [c0,c1,c2,c3,c4,c5,c6,c7]
  rfl

/-- A recurrence for counts from every starting state, including state zero. -/
theorem recurrence (n : ℕ) (i : Fin 10) :
    continuations (n+8) i + 14 * continuations (n+5) i =
    6 * continuations (n+7) i + continuations (n+6) i + 8 * continuations (n+3) i := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.zero_add,c8,c5,c7,c6,c3]
    fin_cases i <;> decide
  | succ n ih =>
    change step (continuations (n+8)) i + 14 * step (continuations (n+5)) i =
      6 * step (continuations (n+7)) i + step (continuations (n+6)) i +
        8 * step (continuations (n+3)) i
    unfold step
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => ih (transition i c))

end
end IntervalCertificates.Pentagons.Language
