import IntervalCertificates.Marks

namespace IntervalCertificates.Pentagons
noncomputable section

/-- Index the support distribution by word length, with one empty word. -/
noncomputable def frequency : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 0 then 1 else 0
  | m+1 => markedTotal m

theorem initialFrequencies (k : ℕ) :
    frequency 0 k = (if k = 0 then 1 else 0) ∧
    frequency 1 k = (if k = 0 then 2 else 0) ∧
    frequency 2 k = (if k = 0 then 5 else 0) := by
  cases k <;> simp [frequency,markedTotal,markedStages,shiftMark]
  split <;> rfl

/-- Coefficient form of ((1-2z)(1-z²)-yz³) F = 1.
    The initial conditions give the coefficients of z⁰, z¹ and z². -/
theorem bivariateRecurrence (n k : ℕ) :
    frequency (n+3) k + 2 * frequency n k =
      2 * frequency (n+2) k + frequency (n+1) k + shiftMark (frequency n) k := by
  cases n with
  | zero =>
    match k with
    | 0 | 1 | k+2 => simp [frequency,markedTotal,markedStages,shiftMark]
  | succ n =>
    match k with
    | 0 | 1 | 2 | k+3 =>
      simp only [frequency, markedTotal, markedStages, shiftMark]
      ring

end
end IntervalCertificates.Pentagons
