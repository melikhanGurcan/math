import IntervalCertificates.Perturbation

/- A positive scale at each shared pair turns a legal word into
   an actual normalized vector on the rows of the finite system. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

private def firstWeightAt (p : Letter) : ℝ := if p = .b then 0 else 1
private def secondWeightAt (p : Letter) : ℝ := if p = .a then 0 else 1

/-- Extra-row weight in units of the current pair's scale.
    The value on the forbidden transition a → b is unused. -/
private def extraAt (x : ℝ) : Letter → Letter → ℝ
  | .a, .a => 1/(x-1)
  | .a, .b => 1
  | .a, .c => 0
  | .b, .a => 3/(x-1)
  | .b, .b => 1/(x+1)
  | .b, .c => 2/x
  | .c, .a => 4/(x-1)
  | .c, .b => 0
  | .c, .c => 2/x

private theorem extraRowsAt {x : ℝ} (hx : 1 < x) (p q : Letter) :
    0 ≤ extraAt x p q ∧ (0 < extraAt x p q ↔ paid p q) := by
  have h₁ : 0 < 1/(x-1) := div_pos one_pos (sub_pos.mpr hx)
  have h₂ : 0 < 3/(x-1) := div_pos (by norm_num) (sub_pos.mpr hx)
  have h₃ : 0 < 1/(x+1) := div_pos one_pos (by linarith)
  have h₄ : 0 < 2/x := div_pos (by norm_num) (by linarith)
  have h₅ : 0 < 4/(x-1) := div_pos (by norm_num) (sub_pos.mpr hx)
  cases p <;> cases q <;> simp [extraAt, paid] <;> exact ⟨by linarith, by linarith⟩

/-- The next pair splits its incoming mass equally if it uses both rows. -/
private def ratioAt (x : ℝ) (p q : Letter) : ℝ :=
  let mass := firstWeightAt p + secondWeightAt p + extraAt x p q
  if q = .c then mass/2 else mass

private theorem ratioPosAt {x : ℝ} (hx : 1 < x) (p q : Letter) :
    0 < ratioAt x p q := by
  have h : 0 < firstWeightAt p + secondWeightAt p := by
    cases p <;> simp [firstWeightAt, secondWeightAt]
  have h' := add_pos_of_pos_of_nonneg h (extraRowsAt hx p q).1
  simp only [ratioAt]
  split
  · exact div_pos h' (by norm_num)
  · exact h'

private theorem transitionAt {x : ℝ} (hx : 1 < x) (p q : Letter)
    (h : ¬ (p = .a ∧ q = .b)) (s : ℝ) :
    LinkAt x (s * firstWeightAt p) (s * secondWeightAt p)
      (s * ratioAt x p q * firstWeightAt q) (s * ratioAt x p q * secondWeightAt q)
      (s * extraAt x p q) := by
  have hm := (sub_pos.mpr hx).ne'
  have hp : x+1 ≠ 0 := by linarith
  have hx' : x ≠ 0 := by linarith
  have scale (a b : ℝ) (hb : b ≠ 0) :
      s * (a/b*b) = s * a := congrArg (s * ·) (div_mul_cancel₀ a hb)
  have h₁ := scale 1 _ hm
  have h₂ := scale 3 _ hm
  have h₃ := scale 1 _ hp
  have h₄ := scale 2 _ hx'
  have h₅ := scale 4 _ hm
  simp only [one_div] at h₁ h₃
  cases p <;> cases q <;>
    simp [firstWeightAt, secondWeightAt, LinkAt, ratioAt, extraAt] at h ⊢ <;>
    (try constructor) <;> linarith only [h₁, h₂, h₃, h₄, h₅]

variable {m : ℕ} (t : Fin m → ℝ)

private def pairScaleAt (w : Word m) : Fin (m+1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 1
    (fun i s => s * ratioAt (t i) (w i.castSucc) (w i.succ))

private theorem pairScalePosAt (ht : ∀ i, 1 < t i) (w : Word m) (i : Fin (m+1)) :
    0 < pairScaleAt t w i := by
  induction i using Fin.induction with
  | zero => exact one_pos
  | succ i ih =>
    unfold pairScaleAt
    rw [Fin.induction_succ]
    exact mul_pos ih (ratioPosAt (ht i) _ _)

/-- The same scale is used for both appearances of a shared pair. -/
private def rawWeightsAt (w : Word m) : Weights m
  | .inl i => pairScaleAt t w i * firstWeightAt (w i)
  | .inr (.inl i) => pairScaleAt t w i * secondWeightAt (w i)
  | .inr (.inr i) => pairScaleAt t w i.castSucc * extraAt (t i) (w i.castSucc) (w i.succ)

private theorem rawBalancedAt (ht : ∀ i, 1 < t i) (w : Word m) (h : Legal w) : BalancedAt t (rawWeightsAt t w) := by
  intro i
  have hs : pairScaleAt t w i.succ =
      pairScaleAt t w i.castSucc * ratioAt (t i) (w i.castSucc) (w i.succ) := by
    unfold pairScaleAt
    rw [Fin.induction_succ]
  simp only [A, B, E, rawWeightsAt, hs]
  exact transitionAt (ht i) _ _ (h i) _

private theorem rawRowsAt (ht : ∀ i, 1 < t i) (w : Word m) (r : Row m) :
    0 ≤ rawWeightsAt t w r ∧ (0 < rawWeightsAt t w r ↔ uses w r) := by
  rcases r with i | i | i
  · simp only [rawWeightsAt, usesFirst, mul_pos_iff_of_pos_left (pairScalePosAt t ht w i)]
    refine ⟨mul_nonneg (pairScalePosAt t ht w i).le ?_, ?_⟩ <;>
      cases w i <;> simp [firstWeightAt]
  · simp only [rawWeightsAt, usesSecond, mul_pos_iff_of_pos_left (pairScalePosAt t ht w i)]
    refine ⟨mul_nonneg (pairScalePosAt t ht w i).le ?_, ?_⟩ <;>
      cases w i <;> simp [secondWeightAt]
  · simp only [rawWeightsAt, usesExtra, mul_pos_iff_of_pos_left (pairScalePosAt t ht w i.castSucc)]
    exact ⟨mul_nonneg (pairScalePosAt t ht w _).le (extraRowsAt (ht i) _ _).1, (extraRowsAt (ht i) _ _).2⟩

private theorem totalPosAt (ht : ∀ i, 1 < t i) (w : Word m) : 0 < ∑ r, rawWeightsAt t w r := by
  apply sum_pos' (fun r _ => (rawRowsAt t ht w r).1)
  by_cases h : w 0 = .b
  · exact ⟨B 0, mem_univ _, (rawRowsAt t ht w _).2.mpr (by simp [B, usesSecond, h])⟩
  · exact ⟨A 0, mem_univ _, (rawRowsAt t ht w _).2.mpr h⟩

private theorem balancedScaleAt {u : Weights m} (h : BalancedAt t u) (s : ℝ) :
    BalancedAt t (fun r => s * u r) := by
  intro i
  constructor
  · linarith only [congrArg (fun x => s * x) (h i).1]
  · linarith only [congrArg (fun x => s * x) (h i).2]

/-- A legal word of any length yields a normalized certificate on precisely
    its prescribed rows. No assumption of minimality is needed. -/
theorem liftAt (ht : ∀ i, 1 < t i) (w : Word m) (hw : Legal w) :
    ∃ u : Weights m, NormalAt t u ∧ rows u = footprint w := by
  let s := (∑ r, rawWeightsAt t w r)⁻¹
  have hs : 0 < s := inv_pos.mpr (totalPosAt t ht w)
  refine ⟨fun r => s * rawWeightsAt t w r, ⟨fun r => mul_nonneg hs.le (rawRowsAt t ht w r).1,
    balancedScaleAt t (rawBalancedAt t ht w hw) s, ?_⟩, ?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ (totalPosAt t ht w).ne'
  · exact filter_congr fun r _ => (mul_pos_iff_of_pos_left hs).trans (rawRowsAt t ht w r).2

end
end IntervalCertificates.Pentagons
