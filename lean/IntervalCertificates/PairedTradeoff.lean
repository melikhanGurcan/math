import IntervalCertificates.PairedBudget

/- A sequence made entirely of eligible positions. Two positive first-class
   scores are followed by m−1 zero second-class scores and one negative
   second-class score. Intervals [i,j) use zero-based indices. -/
namespace IntervalCertificates.Acoustic.Paired.Run

def first (i j : ℕ) : Cell := ⟨min j 2 - min i 2, 0, 0⟩

def second (m i j : ℕ) : Cell :=
  ⟨0, min j (m+1) - max i 2, if i ≤ m+1 ∧ m+1 < j then 1 else 0⟩

def succeeds (m i j k : ℕ) : Prop :=
  ∃ t x y, t ≤ k ∧ takes (first i j) x t ∧ takes (second m i j) y t ∧
    after ⟨2, 0, 0⟩ ⟨0, m-1, 1⟩ x y ≤ 0

theorem twoUnits (m i j k : ℕ) (hm : 4 ≤ m) :
    succeeds m i j k ↔ 2 ≤ capped (first i j) (second m i j) k := by
  unfold succeeds
  rw [budgetIff]
  let r := capped (first i j) (second m i j) k
  have sz : size ⟨0, m-1, 1⟩ = m := by simp only [size]; omega
  have e : margin ⟨2, 0, 0⟩ ⟨0, m-1, 1⟩ = 2*(m:ℤ)+2 := by
    rw [margin, sz]
    simp [total, size]
  rw [e, sz]
  change 2 * (m:ℤ) + 2 ≤ (↑(2:ℕ) + (m:ℤ)) * ↑r ↔ 2 ≤ r
  constructor
  · intro h
    by_contra h'
    have u := mul_le_mul_of_nonneg_left (show (r:ℤ) ≤ 1 by omega)
      (show 0 ≤ ↑(2:ℕ) + (m:ℤ) by omega)
    omega
  intro h
  have u := mul_le_mul_of_nonneg_left (show 2 ≤ (r:ℤ) by omega)
    (show 0 ≤ ↑(2:ℕ) + (m:ℤ) by omega)
  omega

theorem oneExchange (m i j : ℕ) (hm : 4 ≤ m) (hj : j ≤ m+2) :
    succeeds m i j 1 ↔ i ≤ 1 ∧ j = m+2 := by
  rw [twoUnits m i j 1 hm]
  simp only [capped, first, second]
  split <;> omega

theorem shortBlock (m i j k : ℕ) (hm : 4 ≤ m) (hlen : j-i ≤ 4) :
    succeeds m i j k ↔ i = 0 ∧ j = 4 ∧ 2 ≤ k := by
  rw [twoUnits m i j k hm]
  simp only [capped, first, second]
  split <;> omega

/-- The shortest successful span drops from m+1 to four when permitting
    one additional exchange. No excluded positions are needed. -/
theorem exactSpans (m : ℕ) (hm : 4 ≤ m) :
    succeeds m 1 (m+2) 1 ∧
    (∀ i j, j ≤ m+2 → succeeds m i j 1 → m+1 ≤ j-i) ∧
    succeeds m 0 4 2 ∧
    (∀ i j k, succeeds m i j k → 4 ≤ j-i) := by
  refine ⟨(oneExchange _ _ _ hm le_rfl).mpr ⟨le_rfl,rfl⟩, ?_,
    (shortBlock _ _ _ _ hm le_rfl).mpr ⟨rfl,rfl,le_rfl⟩, ?_⟩
  · intro i j hj ok
    obtain ⟨hi, he⟩ := (oneExchange _ _ _ hm hj).mp ok
    omega
  intro i j k ok
  by_contra h
  obtain ⟨hi, hj, _⟩ := (shortBlock _ _ _ _ hm (by omega)).mp ok
  omega

end IntervalCertificates.Acoustic.Paired.Run
