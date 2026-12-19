import IntervalCertificates.BoxDual
import IntervalCertificates.Shared

/- Model rows and upper and lower bounds are counted separately. The same
   witness attains both lower bounds. The lower bounds must hold for every
   normalized optimal certificate, including degenerate mixtures. -/
namespace IntervalCertificates.Axis.DelayBox
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def minimumRows (r d a b l h s : ℝ) (m n : ℕ) : Prop :=
  (∃ x, shifted r d a b l h s x) ∧
  (∃ u p q, normalized u p q ∧ displacedScore r d a b l h u p q = s ∧
    rowMass u = m ∧ rowMass u + rowMass p + rowMass q = n) ∧
  ∀ u p q, normalized u p q → displacedScore r d a b l h u p q = s →
    m ≤ rowMass u ∧ n ≤ rowMass u + rowMass p + rowMass q

private theorem massSum {k : ℕ} (x : Fin k → ℝ) :
    rowMass x = ∑ j, if x j ≠ 0 then (1 : ℕ) else 0 := by
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

theorem firstSizes :
    rowMass (onSlice (1/9) (1/9) 0 (2/9) 0) = 3 ∧
    rowMass (onSlice (1/9) (1/9) 0 (2/9) 0) +
      rowMass ![2/9,0,0,0,0,0] + rowMass ![0,0,1/9,0,0,0] = 5 := by
  norm_num [massSum, Fin.sum_univ_succ, onSlice]

theorem cappedSizes :
    rowMass cappedRows = 3 ∧ rowMass cappedRows + rowMass ![3/7,0,0,0,0,3/7] +
      rowMass (0 : Fin 6 → ℝ) = 5 := by
  norm_num [massSum, Fin.sum_univ_succ, cappedRows]

theorem lastSizes :
    rowMass finalRows = 4 ∧ rowMass finalRows + rowMass ![2/7,0,0,0,0,0] +
      rowMass ![0,0,1/7,0,0,0] = 6 := by
  norm_num [massSum, Fin.sum_univ_succ, finalRows]

private theorem massSubset {k : ℕ} (x : Fin k → ℝ) (S : Finset (Fin k))
    (h : ∀ j ∈ S, 0 < x j) : S.card ≤ rowMass x := by
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h j hj).ne'⟩

variable {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

private theorem massThree (i : Fin 26) (hi : i = 18 ∨ i = 23)
    (h6 : 0 < u 6) (h24 : 0 < u 24) (h : 0 < u i) : 3 ≤ rowMass u := by
  have g := massSubset u {6,24,i} (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> assumption)
  have e : ({6,24,i} : Finset (Fin 26)).card = 3 := by
    rcases hi with rfl|rfl <;> decide
  exact e ▸ g

private theorem massFour (h6 : 0 < u 6) (h24 : 0 < u 24)
    (h17 : 0 < u 17) (h18 : 0 < u 18) : 4 ≤ rowMass u := by
  have g := massSubset u {6,17,18,24} (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> assumption)
  rw [show ({6,17,18,24} : Finset (Fin 26)).card = 4 by decide] at g
  exact g

private theorem massSides (p0 : 0 < p 0) (second : 0 < p 5 ∨ 0 < q 2) :
    2 ≤ rowMass p + rowMass q := by
  rcases second with h|h
  · have g := massSubset p {0,5} (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl <;> assumption)
    rw [show ({0,5} : Finset (Fin 6)).card = 2 by decide] at g
    omega
  · have g := massSubset p {0} (by simpa using p0)
    have j := massSubset q {2} (by simpa using h)
    simp only [card_singleton] at g j
    omega

theorem sizesFromWeights {α β γ : ℝ} (a0 : 0 ≤ α) (b0 : 0 ≤ β) (c0 : 0 ≤ γ)
    (one : α+β+γ=1) (h23 : u 23=α/9) (h18 : u 18=(β+γ)/7) (h17 : u 17=γ/7)
    (h6 : u 6=α/9+3*β/7+γ/7) (h24 : u 24=2*α/9+2*β/7+γ/7)
    (hp : 2*α/9+3*β/7+2*γ/7 ≤ p 0) (hq : α/9+γ/7 ≤ q 2) (hh : 3*β/7 ≤ p 5) :
    (3 ≤ rowMass u ∧ 5 ≤ rowMass u + rowMass p + rowMass q) ∧
    (0 < γ → 4 ≤ rowMass u ∧ 6 ≤ rowMass u + rowMass p + rowMass q) := by
  have g6 : 0 < u 6 := by linarith
  have g24 : 0 < u 24 := by linarith
  have gs : 2 ≤ rowMass p + rowMass q :=
    massSides (by linarith) (or_iff_not_imp_left.mpr (by intro; linarith))
  have gu : 3 ≤ rowMass u := by
    by_cases v : 0 < α
    · exact massThree 23 (.inr rfl) g6 g24 (by linarith)
    · exact massThree 18 (.inl rfl) g6 g24 (by linarith)
  refine ⟨⟨gu, by omega⟩,fun h => ?_⟩
  have g := massFour g6 g24 (by linarith) (by linarith)
  exact ⟨g, by omega⟩
end
end IntervalCertificates.Axis.DelayBox
