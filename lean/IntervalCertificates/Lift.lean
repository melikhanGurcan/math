import IntervalCertificates.Words

/- A positive scale at each shared pair turns a legal word into
   an actual normalized vector on the rows of the finite system. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

private def firstWeight (p : Letter) : ℝ := if p = .b then 0 else 1
private def secondWeight (p : Letter) : ℝ := if p = .a then 0 else 1

/-- Ratio of the next pair's scale to the current scale.
    The value on the forbidden transition a → b is unused. -/
private def ratio : Letter → Letter → ℝ
  | .a, .a => 2
  | .a, .b => 1
  | .a, .c => 1/2
  | .b, .a => 4
  | .b, .b => 4/3
  | .b, .c => 1
  | .c, .a => 6
  | .c, .b => 2
  | .c, .c => 3/2

/-- Weight on the extra row, in units of the current pair's scale. -/
private def extra : Letter → Letter → ℝ
  | .a, .a => 1
  | .a, .b => 1
  | .a, .c => 0
  | .b, .a => 3
  | .b, .b => 1/3
  | .b, .c => 1
  | .c, .a => 4
  | .c, .b => 0
  | .c, .c => 1

private theorem ratio_pos (p q : Letter) : 0 < ratio p q := by
  cases p <;> cases q <;> norm_num [ratio]

private theorem extra_rows (p q : Letter) :
    0 ≤ extra p q ∧ (0 < extra p q ↔ paid p q) := by
  cases p <;> cases q <;> simp [extra, paid]

private theorem transition (p q : Letter) (h : ¬ (p = .a ∧ q = .b)) (t : ℝ) :
    link (t * firstWeight p) (t * secondWeight p)
      (t * ratio p q * firstWeight q) (t * ratio p q * secondWeight q)
      (t * extra p q) := by
  cases p <;> cases q <;>
    simp [firstWeight, secondWeight, link, ratio, extra] at h ⊢ <;>
    (try constructor) <;> ring

variable {m : ℕ}

private def pairScale (w : Word m) : Fin (m+1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 1
    (fun i t => t * ratio (w i.castSucc) (w i.succ))

private theorem pairScale_pos (w : Word m) (i : Fin (m+1)) :
    0 < pairScale w i := by
  induction i using Fin.induction with
  | zero => exact one_pos
  | succ i ih =>
    unfold pairScale
    rw [Fin.induction_succ]
    exact mul_pos ih (ratio_pos _ _)

/-- The same scale is used for both appearances of a shared pair. -/
private def rawWeights (w : Word m) : Weights m
  | .inl i => pairScale w i * firstWeight (w i)
  | .inr (.inl i) => pairScale w i * secondWeight (w i)
  | .inr (.inr i) => pairScale w i.castSucc * extra (w i.castSucc) (w i.succ)

private theorem rawBalanced (w : Word m) (h : Legal w) : Balanced (rawWeights w) := by
  intro i
  have hs : pairScale w i.succ =
      pairScale w i.castSucc * ratio (w i.castSucc) (w i.succ) := by
    unfold pairScale
    rw [Fin.induction_succ]
  simp only [A, B, E, rawWeights, hs]
  exact transition _ _ (h i) _

private theorem rawRows (w : Word m) (r : Row m) :
    0 ≤ rawWeights w r ∧ (0 < rawWeights w r ↔ uses w r) := by
  rcases r with i | i | i
  · simp only [rawWeights, usesFirst, mul_pos_iff_of_pos_left (pairScale_pos w i)]
    refine ⟨mul_nonneg (pairScale_pos w i).le ?_, ?_⟩ <;>
      cases w i <;> simp [firstWeight]
  · simp only [rawWeights, usesSecond, mul_pos_iff_of_pos_left (pairScale_pos w i)]
    refine ⟨mul_nonneg (pairScale_pos w i).le ?_, ?_⟩ <;>
      cases w i <;> simp [secondWeight]
  · simp only [rawWeights, usesExtra, mul_pos_iff_of_pos_left (pairScale_pos w i.castSucc)]
    exact ⟨mul_nonneg (pairScale_pos w _).le (extra_rows _ _).1, (extra_rows _ _).2⟩

private theorem total_pos (w : Word m) : 0 < ∑ r, rawWeights w r := by
  apply sum_pos' (fun r _ => (rawRows w r).1)
  by_cases h : w 0 = .b
  · exact ⟨B 0, mem_univ _, (rawRows w _).2.mpr (by simp [B, usesSecond, h])⟩
  · exact ⟨A 0, mem_univ _, (rawRows w _).2.mpr h⟩

private theorem balanced_scale {u : Weights m} (h : Balanced u) (t : ℝ) :
    Balanced (fun r => t * u r) := by
  intro i
  constructor
  · linarith only [congrArg (fun x => t * x) (h i).1]
  · linarith only [congrArg (fun x => t * x) (h i).2]

/-- A legal word of any length yields a normalized certificate on precisely
    its prescribed rows. No assumption of minimality is needed. -/
theorem liftWord (w : Word m) (hw : Legal w) :
    ∃ u : Weights m, Normal u ∧ rows u = footprint w := by
  let t := (∑ r, rawWeights w r)⁻¹
  have ht : 0 < t := inv_pos.mpr (total_pos w)
  refine ⟨fun r => t * rawWeights w r, ⟨fun r => mul_nonneg ht.le (rawRows w r).1,
    balanced_scale (rawBalanced w hw) t, ?_⟩, ?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ (total_pos w).ne'
  · exact filter_congr fun r _ => (mul_pos_iff_of_pos_left ht).trans (rawRows w r).2

end
end IntervalCertificates.Pentagons
