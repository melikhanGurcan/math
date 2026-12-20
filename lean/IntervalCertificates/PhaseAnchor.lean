import IntervalCertificates.PhaseMinimax

/- One required label (0,0) and a quota of two. Since discarding
   optional labels preserves feasibility, a pair suffices. -/
namespace IntervalCertificates.Acoustic.Phase
noncomputable section
open Finset

def inc (Q : ℝ → ℤ) (x a : ℝ) := Q (a+x) - Q x
def lo (Q : ℝ → ℤ) (a : ℝ) := Q (a-1/2)
def hi (Q : ℝ → ℤ) (a : ℝ) := Q (a+1/2)

def Hard (Q : ℝ → ℤ) (a b : ℝ) :=
  2 ≤ hi Q a - lo Q b ∨ 2 ≤ hi Q b - lo Q a

variable {I : Type} {Q : ℝ → ℤ} (h : Nearest Q)
include h

theorem inside (x : ℝ) (l : -(1/2) ≤ x) (u : x ≤ 1/2) : Q x = 0 := by
  simpa using atEven h x 0 (by rw [Int.cast_zero, zero_add, sub_zero]; exact abs_le.mpr ⟨l,u⟩)

theorem choices (x : ℝ) :
    0 ≤ inc Q x (3/4) ∧ inc Q x (3/4) ≤ 1 ∧ 1 ≤ inc Q x (5/4) ∧
    inc Q x (5/4) ≤ 2 ∧ 0 ≤ inc Q x 1 ∧ inc Q x 1 ≤ 2 ∧
    inc Q x (5/4) ≤ inc Q x (3/4)+1 ∧
    inc Q x (5/4) ≤ inc Q x 1 + 1 ∧ inc Q x 1 ≤ inc Q x (3/4)+1 := by
  have a := abs_le.mp (h.err x)
  have b := abs_le.mp (h.err (3/4+x))
  have c := abs_le.mp (h.err (5/4+x))
  have d := abs_le.mp (h.err (1+x))
  unfold inc
  have e : -1 < Q (3/4+x) - Q x := by
    exact_mod_cast (show (-1:ℝ) < Q (3/4+x) - (Q x:ℝ) by linarith)
  have f : Q (3/4+x) - Q x < 2 := by
    exact_mod_cast (show (Q (3/4+x):ℝ) - Q x < 2 by linarith)
  have g : 0 < Q (5/4+x) - Q x := by
    exact_mod_cast (show (0:ℝ) < Q (5/4+x) - (Q x:ℝ) by linarith)
  have j : Q (5/4+x) - Q x < 3 := by
    exact_mod_cast (show (Q (5/4+x):ℝ) - Q x < 3 by linarith)
  have k : Q (5/4+x) < Q (3/4+x) + 2 := by
    exact_mod_cast (show (Q (5/4+x):ℝ) < Q (3/4+x) + 2 by linarith)
  have l : Q (5/4+x) < Q (1+x) + 2 := by
    exact_mod_cast (show (Q (5/4+x):ℝ) < Q (1+x) + 2 by linarith)
  have m : Q (1+x) < Q (3/4+x) + 2 := by
    exact_mod_cast (show (Q (1+x):ℝ) < Q (3/4+x) + 2 by linarith)
  omega

def leftFive : Fin 4 → ℝ := ![5/4,3/4,5/4,3/4]
def rightFive : Fin 4 → ℝ := ![1,5/4,3/4,1]

theorem fiveSelection (s t : ℝ) :
    ∃ i : Fin 4, inc Q s (leftFive i) = inc Q t (rightFive i) := by
  have a := choices h s
  have b := choices h t
  by_cases u : inc Q s (5/4) = inc Q t 1
  · exact ⟨0,u⟩
  by_cases v : inc Q s (3/4) = inc Q t 1
  · exact ⟨3,v⟩
  by_cases w : inc Q s (5/4) = inc Q t (3/4)
  · exact ⟨2,w⟩
  exact ⟨1,show inc Q s (3/4) = inc Q t (5/4) by omega⟩

theorem fiveHard (i : Fin 4) : Hard Q (leftFive i) (rightFive i) := by
  have a : hi Q (5/4) = 2 := by simpa [hi] using atEven h (5/4+1/2) 1 (by norm_num)
  have b : hi Q 1 = 2 := by simpa [hi] using atEven h (1+1/2) 1 (by norm_num)
  have c : lo Q (3/4) = 0 := inside h _ (by norm_num) (by norm_num)
  have d : lo Q 1 = 0 := inside h _ (by norm_num) (by norm_num)
  fin_cases i
  · change Hard Q (5/4) 1
    exact Or.inl (by rw [a,d];decide)
  · change Hard Q (3/4) (5/4)
    exact Or.inr (by rw [a,c];decide)
  · change Hard Q (5/4) (3/4)
    exact Or.inl (by rw [a,c];decide)
  · change Hard Q (3/4) 1
    exact Or.inr (by rw [b,c];decide)

theorem hardWitness (a b : ℝ) (g : Hard Q a b) :
    ∃ s t, 2 ≤ inc Q s a - inc Q t b ∨ 2 ≤ inc Q t b - inc Q s a := by
  have x : ∀ z, inc Q (1/2) z = hi Q z := by intro z; simp only [inc,hi,half h,sub_zero]
  have y : ∀ z, inc Q (-(1/2)) z = lo Q z := by
    intro z
    simp only [inc,lo,sub_eq_add_neg,neg_zero,add_zero,inside h (-(1/2)) le_rfl (by norm_num)]
  rcases g with g|g
  · exact ⟨1/2,-(1/2),Or.inl (by rw [x,y];exact g)⟩
  · exact ⟨-(1/2),1/2,Or.inr (by rw [x,y];exact g)⟩

end
end IntervalCertificates.Acoustic.Phase
