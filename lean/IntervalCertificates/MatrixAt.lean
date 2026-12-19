import IntervalCertificates.Perturbation
import IntervalCertificates.Deletions

/- The perturbed matrix, with no sign restriction on its real slopes.
   In particular the dual interpretation does not require a lifting lemma. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

/-- The extra row in block i has coefficients (1, -t i). -/
def blockValueAt (t : Fin m → ℝ) (i : Fin m) (z : ℝ × ℝ) (r : Row m) : ℝ :=
  (if r = A i.castSucc then z.1 else 0) +
  (if r = B i.castSucc then z.1 + 2*z.2 else 0) +
  (if r = A i.succ then -z.1 + z.2 else 0) +
  (if r = B i.succ then -z.1 - z.2 else 0) +
  (if r = E i then z.1 - t i*z.2 else 0)

def rowValueAt (t : Fin m → ℝ) (x : Point m) (r : Row m) : ℝ :=
  ∑ i, blockValueAt t i (x i) r

def PrimalAt (t : Fin m → ℝ) (D : Finset (Row m)) (x : Point m) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ r ∉ D, rowValueAt t x r ≤ -1 + ρ

theorem matrixAtTwo (x : Point m) (r : Row m) :
    rowValueAt (fun _ => 2) x r = rowValue x r := rfl

private theorem weightedIndicatorAt (u : Weights m) (v : Row m) (z : ℝ) :
    (∑ r, u r * (if r = v then z else 0)) = u v * z := by
  simp [mul_ite]

theorem balancedValueAt (t : Fin m → ℝ) (u : Weights m) (h : BalancedAt t u) (x : Point m) :
    (∑ r, u r * rowValueAt t x r) = 0 := by
  simp only [rowValueAt, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp only [blockValueAt, mul_add, sum_add_distrib, weightedIndicatorAt]
  have ha := congrArg (fun y => y * (x i).1) (h i).1
  have hb := congrArg (fun y => y * (x i).2) (h i).2
  linarith only [ha,hb]

private theorem testBlockAt (t : Fin m → ℝ) (u : Weights m) (i : Fin m) (z : ℝ × ℝ)
    (h : ∀ x : Point m, (∑ r, u r * rowValueAt t x r) = 0) :
    (∑ r, u r * blockValueAt t i z r) = 0 := by
  let x : Point m := fun j => if j = i then z else (0,0)
  have he (r : Row m) : rowValueAt t x r = blockValueAt t i z r := by
    unfold rowValueAt
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hne
      simp [x,hne,blockValueAt]
    · simp
  simpa only [he] using h x

/-- Cancellation is equivalent to both link equations at every block. -/
theorem balancedIffAt (t : Fin m → ℝ) (u : Weights m) :
    BalancedAt t u ↔ ∀ x : Point m, (∑ r, u r * rowValueAt t x r) = 0 := by
  refine ⟨balancedValueAt t u,?_⟩
  intro h i
  have hx := testBlockAt t u i (1,0) h
  have hy := testBlockAt t u i (0,1) h
  simp only [blockValueAt,mul_add,sum_add_distrib,weightedIndicatorAt] at hx hy
  constructor <;> linarith only [hx,hy]

theorem normalIffAt (t : Fin m → ℝ) (u : Weights m) :
    NormalAt t u ↔ (∀ r, 0 ≤ u r) ∧
      (∀ x : Point m, (∑ r, u r * rowValueAt t x r) = 0) ∧ (∑ r, u r) = 1 := by
  rw [NormalAt,balancedIffAt]

theorem originFeasibleAt (t : Fin m → ℝ) (D : Finset (Row m)) :
    PrimalAt t D (fun _ => (0,0)) 1 := by
  refine ⟨zero_le_one, ?_⟩
  simp [rowValueAt, blockValueAt]

/-- A certificate also bounds the optimum after deleting any zero-weight rows. -/
theorem remainingBoundAt {t : Fin m → ℝ} {D : Finset (Row m)} {u : Weights m}
    {x : Point m} {ρ : ℝ} (h : NormalAt t u) (hu : ∀ r ∈ D, u r = 0)
    (hp : PrimalAt t D x ρ) : 1 ≤ ρ := by
  have b : (∑ r, u r * rowValueAt t x r) ≤ ∑ r, u r * (-1+ρ) := by
    apply sum_le_sum
    intro r _
    by_cases hr : r ∈ D
    · simp [hu r hr]
    exact mul_le_mul_of_nonneg_left (hp.2 r hr) (h.1 r)
  rw [balancedValueAt t _ h.2.1, ← sum_mul, h.2.2, one_mul] at b
  linarith

theorem radiusOneAt {t : Fin m → ℝ} {u : Weights m} (h : NormalAt t u) :
    PrimalAt t ∅ (fun _ => (0,0)) 1 ∧
      ∀ x : Point m, ∀ ρ, PrimalAt t ∅ x ρ → 1 ≤ ρ :=
  ⟨originFeasibleAt t ∅, fun _ _ hp => remainingBoundAt h (by simp) hp⟩

end
end IntervalCertificates.Pentagons
