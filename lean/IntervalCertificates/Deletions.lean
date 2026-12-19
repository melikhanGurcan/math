import IntervalCertificates.Words
import Mathlib.Tactic.FinCases

/- The primal matrix for chains sharing a row pair, and improving deletions. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ}

/-- The coordinates assigned to each two-column block. -/
abbrev Point (m : ℕ) := Fin m → ℝ × ℝ

/-- Block contribution to one of the 3m+2 rows. -/
def blockValue (i : Fin m) (z : ℝ × ℝ) (r : Row m) : ℝ :=
  (if r = A i.castSucc then z.1 else 0) +
  (if r = B i.castSucc then z.1 + 2*z.2 else 0) +
  (if r = A i.succ then -z.1 + z.2 else 0) +
  (if r = B i.succ then -z.1 - z.2 else 0) +
  (if r = E i then z.1 - 2*z.2 else 0)

/-- A shared row receives both contributions. -/
def rowValue (x : Point m) (r : Row m) : ℝ := ∑ i, blockValue i (x i) r

def Primal (D : Finset (Row m)) (x : Point m) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ r ∉ D, rowValue x r ≤ -1 + ρ

def Improves (D : Finset (Row m)) : Prop :=
  ∃ (x : Point m) (ρ : ℝ), Primal D x ρ ∧ ρ < 1

theorem originFeasible (D : Finset (Row m)) :
    Primal D (fun _ => (0,0)) 1 := by
  refine ⟨zero_le_one, ?_⟩
  simp [rowValue, blockValue]

private theorem weightedIndicator (u : Weights m) (v : Row m) (t : ℝ) :
    (∑ r, u r * (if r = v then t else 0)) = u v * t := by
  simp [mul_ite]

theorem balancedValue (u : Weights m) (h : Balanced u) (x : Point m) :
    (∑ r, u r * rowValue x r) = 0 := by
  simp only [rowValue, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp only [blockValue, mul_add, sum_add_distrib, weightedIndicator]
  have ha := congrArg (fun t => t*(x i).1) (h i).1
  have hb := congrArg (fun t => t*(x i).2) (h i).2
  linarith only [ha,hb]

theorem remainingBound {D : Finset (Row m)} {u : Weights m} {x : Point m} {ρ : ℝ}
    (h : Normal u) (hu : ∀ r ∈ D, u r = 0) (hp : Primal D x ρ) : 1 ≤ ρ := by
  have b : (∑ r, u r * rowValue x r) ≤ ∑ r, u r * (-1+ρ) := by
    apply sum_le_sum
    intro r _
    by_cases hr : r ∈ D
    · simp [hu r hr]
    exact mul_le_mul_of_nonneg_left (hp.2 r hr) (h.1 r)
  rw [balancedValue _ h.2.1, ← sum_mul, h.2.2, one_mul] at b
  linarith

theorem exclusion {D : Finset (Row m)} {u : Weights m} (h : Normal u)
    (hu : ∀ r ∈ D, u r = 0) (hp : Improves D) : False := by
  obtain ⟨_,_,hx,hh⟩ := hp
  exact hh.not_ge (remainingBound h hu hx)

private def deletionWitness (D : Finset (Row m)) : Prop :=
  ∃ x : Point m, ∀ r ∉ D, rowValue x r ≤ -1

private def shift : Row m → Row (m+1)
  | .inl i => A i.succ
  | .inr (.inl i) => B i.succ
  | .inr (.inr i) => E i.succ

private def keep : Row m → Row (m+1)
  | .inl i => A i.castSucc
  | .inr (.inl i) => B i.castSucc
  | .inr (.inr i) => E i.castSucc

private def eight (z : ℝ × ℝ) := (8*z.1,8*z.2)

private theorem blockEight (i : Fin m) (z : ℝ × ℝ) (r : Row m) :
    blockValue i (eight z) r = 8 * blockValue i z r := by
  simp only [blockValue, eight, mul_add, mul_ite, mul_zero]
  congr 2 <;> ring_nf

private theorem blockShift (i : Fin m) (z : ℝ × ℝ) (r : Row m) :
    blockValue i.succ z (shift r) = blockValue i z r := by
  rcases r with j|j|j <;> simp [blockValue, A, B, E, shift]

private theorem blockKeep (i : Fin m) (z : ℝ × ℝ) (r : Row m) :
    blockValue i.castSucc z (keep r) = blockValue i z r := by
  rcases r with j|j|j <;> simp [blockValue, A, B, E, keep, -Fin.castSucc_succ, Fin.succ_castSucc]

private def prepend (x : Point m) : Point (m+1) :=
  Fin.cons (-1,0) (fun i => eight (x i))

private def append (x : Point m) : Point (m+1) :=
  Fin.snoc (fun i => eight (x i)) (3,2)

private theorem oldLeft (x : Point m) (r : Row m) :
    rowValue (prepend x) (shift r) ≤ 7 + 8 * rowValue x r := by
  unfold rowValue
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,blockShift,blockEight]
  apply add_le_add_right
  rcases r with j|j|j <;> simp [blockValue, A, B, E, shift] <;>
    (try split) <;> norm_num

private theorem oldRight (x : Point m) (r : Row m) :
    rowValue (append x) (keep r) ≤ 8 * rowValue x r + 7 := by
  unfold rowValue
  rw [Fin.sum_univ_castSucc, mul_sum]
  simp only [append,Fin.snoc_last,Fin.snoc_castSucc,blockKeep,blockEight]
  apply add_le_add_left
  rcases r with j|j|j <;> simp [blockValue, A, B, E, keep, Fin.succ_last] <;>
    (try split) <;> norm_num


private theorem newLeft (x : Point m) :
    rowValue (prepend x) (A 0) = -1 ∧ rowValue (prepend x) (B 0) = -1 ∧
      rowValue (prepend x) (E 0) = -1 := by
  have h (i : Fin (m+1)) : (0 : Fin (m+2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [rowValue, Fin.sum_univ_succ, blockValue, A, B, E, prepend, h]

private theorem newRight (x : Point m) :
    rowValue (append x) (A (Fin.last (m+1))) = -1 ∧
    rowValue (append x) (B (Fin.last (m+1))) = -5 ∧
    rowValue (append x) (E (Fin.last m)) = -1 := by
  have h {n : ℕ} (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  simp [rowValue, Fin.sum_univ_castSucc, blockValue, A, B, E, append,
    -Fin.castSucc_succ, Fin.succ_castSucc, h]
  norm_num

private theorem extendLeft {D : Finset (Row m)} {D' : Finset (Row (m+1))}
    (h : deletionWitness D) (hs : ∀ r ∈ D, shift r ∈ D') : deletionWitness D' := by
  obtain ⟨x,hx⟩ := h
  have old (r : Row m) (hr : shift r ∉ D') : rowValue (prepend x) (shift r) ≤ -1 := by
    linarith only [oldLeft x r, hx r (fun hh => hr (hs r hh))]
  refine ⟨prepend x,?_⟩
  rintro (i|i|i)
  · cases i using Fin.cases with
    | zero => exact fun _ => (newLeft x).1.le
    | succ i => exact old (A i)
  · cases i using Fin.cases with
    | zero => exact fun _ => (newLeft x).2.1.le
    | succ i => exact old (B i)
  · cases i using Fin.cases with
    | zero => exact fun _ => (newLeft x).2.2.le
    | succ i => exact old (E i)

private theorem extendRight {D : Finset (Row m)} {D' : Finset (Row (m+1))}
    (h : deletionWitness D) (hs : ∀ r ∈ D, keep r ∈ D') : deletionWitness D' := by
  obtain ⟨x,hx⟩ := h
  have old (r : Row m) (hr : keep r ∉ D') : rowValue (append x) (keep r) ≤ -1 := by
    linarith only [oldRight x r, hx r (fun hh => hr (hs r hh))]
  refine ⟨append x,?_⟩
  rintro (i|i|i)
  · cases i using Fin.lastCases with
    | last => exact fun _ => (newRight x).1.le
    | cast i => exact old (A i)
  · cases i using Fin.lastCases with
    | last =>
      intro _
      exact (newRight x).2.1.le.trans (by norm_num)
    | cast i => exact old (B i)
  · cases i using Fin.lastCases with
    | last => exact fun _ => (newRight x).2.2.le
    | cast i => exact old (E i)

private def pairs (i : Fin m) : Prop :=
  deletionWitness {A i.castSucc, B i.castSucc} ∧
  deletionWitness {B i.castSucc, A i.succ} ∧
  deletionWitness {A i.succ, B i.succ} ∧
  deletionWitness {B i.succ, E i} ∧
  deletionWitness {A i.castSucc, E i}

private theorem onePair : pairs (0 : Fin 1) := by
  refine ⟨⟨fun _ => (3,2),?_⟩,⟨fun _ => (-1,2),?_⟩,⟨fun _ => (-1,0),?_⟩,
    ⟨fun _ => (-1,-2),?_⟩,⟨fun _ => (3,-2),?_⟩⟩
  all_goals
    rintro (i|i|i) hi <;> fin_cases i <;>
      simp [rowValue,blockValue,A,B,E,Fin.ext_iff] at hi ⊢ <;> norm_num at hi ⊢

private theorem pairLeft (i : Fin m) (h : pairs i) : pairs i.succ := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  refine ⟨extendLeft ha ?_,extendLeft hb ?_,extendLeft hc ?_,
    extendLeft hd ?_,extendLeft he ?_⟩
  all_goals
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [A,B,E,shift]

private theorem pairRight (i : Fin m) (h : pairs i) : pairs i.castSucc := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  refine ⟨extendRight ha ?_,extendRight hb ?_,extendRight hc ?_,
    extendRight hd ?_,extendRight he ?_⟩
  all_goals
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [A,B,E,keep]

private theorem everyPair (i : Fin m) : pairs i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | succ i => exact pairLeft i (ih i)
    | zero =>
      cases m with
      | zero => exact onePair
      | succ n => exact pairRight 0 (ih 0)


private theorem tripleBase :
    deletionWitness {E (0 : Fin 3),E 1,E 2} := by
  refine ⟨fun i => (3 * (i.val : ℝ) - 1,-4),?_⟩
  rintro (i|i|i) hi <;> fin_cases i <;>
    simp [rowValue,Fin.sum_univ_three,blockValue,A,B,E] at hi ⊢ <;>
    norm_num [Fin.ext_iff] at hi ⊢

private theorem everyTriple (i j k : Fin m) (h : i.val+1 = j.val)
    (g : j.val+1 = k.val) : deletionWitness {E i,E j,E k} := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases left : i.val = 0
    · by_cases small : m = 2
      · subst m
        have hi : i = 0 := Fin.ext left
        have hj : j = 1 := Fin.ext (show j.val = 1 by omega)
        have hk : k = 2 := Fin.ext (show k.val = 2 by omega)
        rw [hi,hj,hk]
        exact tripleBase
      let i' : Fin m := ⟨i.val,by omega⟩
      let j' : Fin m := ⟨j.val,by omega⟩
      let k' : Fin m := ⟨k.val,by omega⟩
      apply extendRight (ih i' j' k' h g)
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [keep,E,i',j',k',Fin.ext_iff]
    · let i' : Fin m := ⟨i.val-1,by omega⟩
      let j' : Fin m := ⟨j.val-1,by omega⟩
      let k' : Fin m := ⟨k.val-1,by omega⟩
      apply extendLeft (ih i' j' k' (by simp [i',j']; omega) (by simp [j',k']; omega))
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [shift,E,i',j',k',Fin.ext_iff] <;> omega

/-- For a nonempty chain, each indicated cut admits radius zero.
    Each induction step multiplies the previous point by eight, then adds
    the new two-column block. Its effect on any old row is at most seven. -/
theorem cutZero (hm : 0 < m) {D : Finset (Row m)} (hd : Cut m D) :
    ∃ x, Primal D x 0 := by
  have hw : deletionWitness D := by
    cases hd with
    | vertical i =>
      cases m with
      | zero => omega
      | succ n =>
        cases i using Fin.cases with
        | zero => exact (everyPair (0 : Fin (n+1))).1
        | succ j => exact (everyPair j).2.2.1
    | across i => exact (everyPair i).2.1
    | near i => exact (everyPair i).2.2.2.2
    | far i => exact (everyPair i).2.2.2.1
    | triple i j k h g => exact everyTriple i j k h g
  obtain ⟨x,hx⟩ := hw
  exact ⟨x,le_rfl,by simpa using hx⟩

theorem cutImproves (hm : 0 < m) {D : Finset (Row m)} (hd : Cut m D) :
    Improves D := by
  obtain ⟨x,hx⟩ := cutZero hm hd
  exact ⟨x,0,hx,zero_lt_one⟩

end
end IntervalCertificates.Pentagons
