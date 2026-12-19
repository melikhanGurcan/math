import IntervalCertificates.ShiftRounding

namespace IntervalCertificates.Acoustic.Phase

/-- Nearest integer with ties to the even integer. -/
structure Nearest (Q : ℝ → ℤ) : Prop where
  err : ∀ x, |(Q x : ℝ) - x| ≤ 1/2
  tie : ∀ x, |(Q x : ℝ) - x| = 1/2 → ∃ n : ℤ, Q x = n + n

variable {Q : ℝ → ℤ} (h : Nearest Q)
include h

theorem evenAt (x : ℝ) (a : (Q x : ℝ) - x = 1/2 ∨ x - Q x = 1/2) :
    ∃ n : ℤ, Q x = n+n := by
  apply h.tie
  rcases a with a|a
  · rw [a, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  · rw [abs_sub_comm,a,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]

theorem atEven (x : ℝ) (n : ℤ) (a : |x-((n:ℝ)+n)| ≤ 1/2) : Q x = n+n := by
  have t := abs_le.mp (h.err x)
  have b := abs_le.mp a
  have l : n+n-1 ≤ Q x := by exact_mod_cast (show (n:ℝ)+n-1 ≤ Q x by linarith)
  have u : Q x ≤ n+n+1 := by exact_mod_cast (show (Q x:ℝ) ≤ (n:ℝ)+n+1 by linarith)
  by_contra bad
  have z : (Q x:ℝ)-x = 1/2 ∨ x-Q x = 1/2 := by
    rcases (show Q x = n+n+1 ∨ Q x = n+n-1 by omega) with e|e
    · left
      have e' : (Q x:ℝ) = (n:ℝ)+n+1 := by exact_mod_cast e
      linarith
    · right
      have e' : (Q x:ℝ) = (n:ℝ)+n-1 := by exact_mod_cast e
      linarith
  obtain ⟨k,hk⟩ := evenAt h x z
  omega

theorem half : Q (1/2) = 0 := by
  simpa using atEven h (1/2) 0 (by norm_num)

/-- The same phase, putting the subtracted timestamp at +1/2,
    maximizes the increment for every real offset z. -/
theorem increment (x z : ℝ) : Q (x+z) - Q x ≤ Q (1/2+z) := by
  by_contra bad
  have k : Q (1/2+z) + 1 ≤ Q (x+z) - Q x := by omega
  have a : (Q (1/2+z) : ℝ) + 1 ≤ Q (x+z) - (Q x:ℝ) := by exact_mod_cast k
  have p := abs_le.mp (h.err x)
  have q := abs_le.mp (h.err (x+z))
  have r := abs_le.mp (h.err (1/2+z))
  have e : Q (1/2+z) + 1 = Q (x+z) - Q x := by
    exact_mod_cast (show (Q (1/2+z):ℝ) + 1 = Q (x+z) - (Q x:ℝ) by linarith)
  obtain ⟨i,hi⟩ := evenAt h x (Or.inr (by linarith))
  obtain ⟨j,hj⟩ := evenAt h (x+z) (Or.inl (by linarith))
  obtain ⟨l,hl⟩ := evenAt h (1/2+z) (Or.inr (by linarith))
  omega

theorem extremum (z : ℝ) :
    IsGreatest (Set.range fun x : ℝ => Q (x+z)-Q x) (Q (1/2+z)) := by
  constructor
  · exact ⟨1/2,by simp only [half h, sub_zero]⟩
  · rintro _ ⟨x,rfl⟩
    exact increment h x z

end IntervalCertificates.Acoustic.Phase
