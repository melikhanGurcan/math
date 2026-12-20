import IntervalCertificates.SharedCenter

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared

/-- A direct arrival x and its echo y hit a displayed window at v.
    Any remaining arrival must fit the latent window at z. -/
def Served (x y v z : ℝ) :=
  (|x-v| ≤ 1 ∨ |y-v| ≤ 1) ∧
  (|x-v| ≤ 1 ∨ |x-z| ≤ 1) ∧ (|y-v| ≤ 1 ∨ |y-z| ≤ 1)

theorem separateWall :
    Served 22 38 22 38 ∧ Served 21 37 37 21 := by
  norm_num [Served]

/-- At a site 22 units away, no emission, wall in the box and allowed
    clock shift allow both receivers to use the same hidden centre. -/
theorem wall {W c : ℝ} (hw : 58 ≤ W) (hc : |c| ≤ 2) (e z : ℝ) :
    ¬ (Served (e+22) (e+W-22) 22 z ∧
       Served (e+22-1+c) (e+W-22-1+c) 37 z) := by
  rw [abs_le] at hc
  simp only [Served,abs_le]
  rintro ⟨⟨h₀,_,r⟩,⟨h₁,d,_⟩⟩
  have direct : -(1:ℝ) ≤ e+22-22 ∧ e+22-22 ≤ 1 := by
    rcases h₀ with a|b
    · exact a
    rcases h₁ with u|v <;> exfalso <;> linarith
  rcases r with r|r
  · linarith
  rcases d with d|d <;> linarith

end IntervalCertificates.Acoustic.Hidden.Residual.Shared
