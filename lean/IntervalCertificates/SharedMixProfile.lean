import Mathlib.Data.Countable.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- One shared closed window on freely positioned, indexed records.
   Record i has W i + D i indices. Its optimum is required to be W i.
   A location at the pooled optimum contributes x i on that record. -/

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
open Finset
noncomputable section
variable {Y : Type} {a : Finset Y} {W D x : Y → ℕ} {ε : Y → ℝ} {C : ℕ}

def contributes (e : ℝ) (w d u : ℕ) : Prop :=
  u ≤ w ∧ (e = 0 → u = w ∨ u ≤ d)

def profile (a : Finset Y) (W D : Y → ℕ) (ε : Y → ℝ) (C : ℕ) :=
  (∀ i ∈ a, W i ≤ C) ∧
  ∃ x : Y → ℕ, (∀ i ∈ a, contributes (ε i) (W i) (D i) (x i)) ∧ (∑ i ∈ a, x i) = C

def sliceAt (t : ℕ → ℝ) (s : Finset ℕ) (z e : ℝ) :=
  s.filter (fun j => |z - t j| ≤ e)

def countAt (w d : ℕ) (e : ℝ) (t : ℕ → ℝ) (z : ℝ) :=
  (sliceAt t (range (w+d)) z e).card

def peak (w d : ℕ) (e : ℝ) (t : ℕ → ℝ) :=
  (∀ z, countAt w d e t z ≤ w) ∧ ∃ z, countAt w d e t z = w

def realizes (a : Finset Y) (W D : Y → ℕ) (ε : Y → ℝ)
    (t : Y → ℕ → ℝ) (C : ℕ) :=
  (∀ i ∈ a, peak (W i) (D i) (ε i) (t i)) ∧
  (∀ z, (∑ i ∈ a, countAt (W i) (D i) (ε i) (t i) z) ≤ C) ∧
  (∃ z, (∑ i ∈ a, countAt (W i) (D i) (ε i) (t i) z) = C)

theorem necessary {t : Y → ℕ → ℝ} (h : realizes a W D ε t C) : profile a W D ε C := by
  classical
  obtain ⟨privateMax,upper,z,atZ⟩ := h
  have best (i : Y) (hi : i ∈ a) :
      ∃ y, countAt (W i) (D i) (ε i) (t i) y = W i := by
    exact (privateMax i hi).2
  constructor
  · intro i hi
    obtain ⟨y,hy⟩ := best i hi
    apply le_trans _ (upper y)
    apply le_trans (le_of_eq hy.symm)
    exact single_le_sum (f := fun b => countAt (W b) (D b) (ε b) (t b) y) (fun _ _ => Nat.zero_le _) hi
  refine ⟨_,?_,atZ⟩
  intro i hi
  refine ⟨(privateMax i hi).1 z,?_⟩
  intro point
  obtain ⟨y,hy⟩ := best i hi
  by_cases same : z = y
  · exact Or.inl (same.symm ▸ hy)
  right
  let s := range (W i + D i)
  have dis : Disjoint (sliceAt (t i) s z (ε i)) (sliceAt (t i) s y (ε i)) := by
    apply disjoint_left.mpr
    intro j hj hk
    have l := (mem_filter.mp hj).2
    have r := (mem_filter.mp hk).2
    rw [point,abs_nonpos_iff,sub_eq_zero] at l r
    exact same (l.trans r.symm)
  have q : (sliceAt (t i) s z (ε i)).card + (sliceAt (t i) s y (ε i)).card ≤ W i + D i := by
    rw [← card_union_of_disjoint dis]
    exact (card_le_card (union_subset (filter_subset ..) (filter_subset ..))).trans_eq (card_range _)
  unfold countAt at hy ⊢
  unfold s at q
  omega

/-- Distribute a total so at most one row receives a nonzero amount
    strictly below its cap. No assumption about positive caps is needed. -/
theorem concentrate (a : Finset Y) (U : Y → ℕ) (k : ℕ) (le : k ≤ ∑ i ∈ a, U i) :
    ∃ y : Y → ℕ, (∀ i ∈ a, y i ≤ U i) ∧ (∑ i ∈ a, y i) = k ∧
    ∀ i ∈ a, 0 < y i → y i < U i → ∀ j ∈ a, 0 < y j → y j < U j → i = j := by
  classical
  induction a using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty] at le
    exact ⟨fun _ => 0,by simp,by simp [show k = 0 by omega],by simp⟩
  | @insert p b hp ih =>
    rw [sum_insert hp] at le
    by_cases small : k ≤ U p
    · let y : Y → ℕ := fun i => if i = p then k else 0
      have hp' (i) (pos : 0 < y i) : i = p := by
        by_contra ne
        simp [y,ne] at pos
      refine ⟨y,?_,?_,fun i _ u _ j _ v _ => (hp' i u).trans (hp' j v).symm⟩
      · intro i _
        by_cases eq : i = p
        · simpa [y,eq] using small
        simp [y,eq]
      rw [sum_insert hp,sum_eq_zero (fun i hi => show y i = 0 by
        simp [y,show i ≠ p by exact fun e => hp (e ▸ hi)])]
      simp [y]
    obtain ⟨y,cap,total,one⟩ := ih (k-U p) (by omega)
    let u : Y → ℕ := fun i => if i = p then U p else y i
    have rest (i) (hi : i ∈ b) : u i = y i := if_neg (show i ≠ p from fun e => hp (e ▸ hi))
    have sub (i) (hi : i ∈ insert p b) (thin : u i < U i) : i ∈ b := by
      rcases mem_insert.mp hi with rfl|h
      · simp [u] at thin
      exact h
    refine ⟨u,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · simp [u]
      rw [rest i h]
      exact cap i h
    · rw [sum_insert hp,sum_congr rfl rest,total,show u p = U p by simp [u]]
      omega
    intro i hi l r j hj p' q'
    have m := sub i hi r
    have n := sub j hj q'
    rw [rest i m] at l r
    rw [rest j n] at p' q'
    exact one i m l r j n p' q'

def divided (e : ℝ) (w u : ℕ) := 0 < e ∧ 0 < u ∧ u < w

theorem normal (h : profile a W D ε C) :
    ∃ x : Y → ℕ, (∀ i ∈ a, contributes (ε i) (W i) (D i) (x i)) ∧ (∑ i ∈ a, x i) = C ∧
    ∀ i ∈ a, divided (ε i) (W i) (x i) → ∀ j ∈ a, divided (ε j) (W j) (x j) → i = j := by
  classical
  obtain ⟨_,v,ok,eq⟩ := h
  let U (i) := if 0 < ε i then W i else 0
  let f (i) := if 0 < ε i then v i else 0
  let g (i) := if 0 < ε i then 0 else v i
  have u : ∑ i ∈ a, f i ≤ ∑ i ∈ a, U i := by
    apply sum_le_sum
    intro i hi
    by_cases p : 0 < ε i
    · simpa [f,U,p] using (ok i hi).1
    simp [f,U,p]
  obtain ⟨y,bnd,tot,single⟩ := concentrate a U _ u
  let w (i) := g i + y i
  have ident (i) (p : 0 < ε i) : w i = y i ∧ U i = W i := by simp [w,g,U,p]
  refine ⟨w,?_,?_,?_⟩
  · intro i hi
    by_cases p : 0 < ε i
    · obtain ⟨e,e'⟩ := ident i p
      exact ⟨e.symm ▸ (bnd i hi).trans_eq e',fun q => (p.ne' q).elim⟩
    have zero : y i = 0 := Nat.eq_zero_of_le_zero (by simpa [U,p] using bnd i hi)
    simpa [w,g,p,zero] using ok i hi
  · unfold w
    rw [sum_add_distrib,tot,← sum_add_distrib,← eq]
    exact sum_congr rfl fun i _ => by by_cases p : 0 < ε i <;> simp [g,f,p]
  intro i hi h j hj l
  obtain ⟨pi,qi,ri⟩ := h
  obtain ⟨pj,qj,rj⟩ := l
  obtain ⟨e,e'⟩ := ident i pi
  obtain ⟨z,z'⟩ := ident j pj
  exact single i hi (by omega) (by omega) j hj (by omega) (by omega)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
