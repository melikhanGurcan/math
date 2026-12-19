import IntervalCertificates.BoxCountSpectrum

/- Parallel two-edge paths with a common start and finish and private
intermediate vertices. The source and target can be linear forms. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

/-- Each branch adds one private potential. Its two costs add to H. -/
theorem projection (hn : 0 < n) (s t H : ℝ) (w : Fin n → ℝ) :
    (∃ z : Fin n → ℝ, ∀ i, s-z i ≤ w i ∧ z i-t ≤ H-w i) ↔ s-t ≤ H := by
  constructor
  · rintro ⟨z,hz⟩
    have e := hz ⟨0,hn⟩
    linarith
  · exact fun g => ⟨fun i => s-w i,fun i => by dsimp; constructor <;> linarith⟩

/-- Balance at the intermediate columns, nonnegative multipliers, and
    the total leaving the source. -/
structure Flow (u : ℝ) (x y : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  balance : ∀ i, x i = y i
  mass : ∑ i, x i = u

theorem totals {u : ℝ} {x y : Fin n → ℝ} (f : Flow u x y)
    (H : ℝ) (w : Fin n → ℝ) :
    (∑ i, y i) = u ∧ (∑ i, (w i * x i + (H-w i) * y i)) = H*u := by
  rw [← funext f.balance,← f.mass,Finset.mul_sum]
  refine ⟨rfl,sum_congr rfl ?_⟩
  intro i _
  ring

def used (x : Fin n → ℝ) : Finset (Fin n) := univ.filter fun i => 0 < x i

/-- The paths with positive flow can be chosen freely subject to one
    condition. The empty set occurs exactly at zero mass. -/
theorem flowIff {u : ℝ} (hu : 0 ≤ u) (T : Finset (Fin n)) :
    (∃ x y, Flow u x y ∧ used x = T) ↔ (0 < u ↔ T ≠ ∅) := by
  constructor
  · rintro ⟨x,y,hf,rfl⟩
    constructor
    · intro hp he
      have z (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : x i = 0 := by
        apply le_antisymm _ (hf.nonneg i)
        by_contra! h
        have e : i ∈ used x := mem_filter.mpr ⟨mem_univ _,h⟩
        simp [he] at e
      exact hp.ne ((sum_eq_zero z).symm.trans hf.mass)
    · intro ht
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
      rw [← hf.mass]
      exact lt_of_lt_of_le (mem_filter.mp hi).2 (single_le_sum
        (f := x) (fun i _ => hf.nonneg i) (mem_univ i))
  · intro g
    by_cases t : T = ∅
    · have z := le_antisymm (not_lt.mp (fun h => (g.mp h) t)) hu
      refine ⟨0,0,⟨fun _ => le_rfl,fun _ => rfl,?_⟩,?_⟩
      · simp [z]
      · simp [used,t]
    have e : (0:ℝ) < T.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr t))
    have p := div_pos (g.mpr t) e
    let x (i : Fin n) := if i ∈ T then u/T.card else 0
    refine ⟨x,x,⟨fun i => ?_,fun i => rfl,?_⟩,?_⟩
    · dsimp [x]
      split
      · exact p.le
      · exact le_rfl
    · simp only [x,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ e.ne'
    · ext i
      by_cases hi : i ∈ T <;> simp [used,x,hi,p]

end
end IntervalCertificates.Axis.DelayBox.Count.Clock
