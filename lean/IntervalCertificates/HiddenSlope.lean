import IntervalCertificates.HiddenExchange

namespace IntervalCertificates.Acoustic.Hidden.Residual
noncomputable section
variable {I : Type} {t : I → ℝ} {ε : ℝ} {s : Finset I} {h k : ℕ}

/-- The exact saving in individual drops from one additional window. -/
def saving (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :=
  cost t ε s h - cost t ε s (h+1)

theorem saveEq (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :
    cost t ε s h = cost t ε s (h+1) + saving t ε s h := by
  have := costAnti (t := t) (ε := ε) (s := s) (show h ≤ h+1 by omega)
  unfold saving
  omega

theorem diminishing (pos : 0 ≤ ε) (h : ℕ) :
    saving t ε s (h+1) ≤ saving t ε s h := by
  have := exchange pos t s (h+1) h (h+1+1) (by omega)
  unfold saving
  omega

theorem savingAnti (pos : 0 ≤ ε) (hk : h ≤ k) :
    saving t ε s k ≤ saving t ε s h := by
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (diminishing pos j) ih

/-- At this integer price, h and h+1 are both optimal window counts. -/
theorem supportLine (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h k : ℕ) :
    cost t ε s h + h * saving t ε s h ≤ cost t ε s k + k * saving t ε s h := by
  let f := fun j => cost t ε s j + j * saving t ε s h
  have down (a b : ℕ) (ab : a ≤ b) (bh : b ≤ h) : f b ≤ f a := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have jh : j ≤ h := by omega
      apply le_trans _ (ih jh)
      have := savingAnti (t := t) (s := s) pos jh
      have := saveEq t ε s j
      unfold f
      rw [Nat.succ_mul]
      omega
  rcases le_total k h with kh|hk
  · exact down k h kh le_rfl
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans ih
    have := savingAnti (t := t) (s := s) pos hj
    have := saveEq t ε s j
    rw [Nat.succ_mul]
    omega

theorem priceEq (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h : ℕ) :
    priced t ε s (saving t ε s h) = cost t ε s h + h * saving t ε s h := by
  apply le_antisymm (pricedLe ..)
  obtain ⟨k,w⟩ := paid t ε s (saving t ε s h)
  rw [← w]
  exact supportLine pos t s h k

end
end IntervalCertificates.Acoustic.Hidden.Residual
