import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace IntervalCertificates

variable {I J : Type} [Fintype I] [Fintype J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def dot {α : Type} [Fintype α] (x y : α → K) : K := ∑ i, x i * y i

def Feasible (M : I → J → K) (b w : I → K) (r : K) (x : J → K) : Prop :=
  0 ≤ r ∧ ∀ i, dot (M i) x ≤ b i + r * w i

def Cancels (M : I → J → K) (l : I → K) : Prop :=
  (∀ i, 0 ≤ l i) ∧ ∀ j, ∑ i, l i * M i j = 0

def Accept (M : I → J → K) (b w : I → K) (r : K) (x : J → K) (l : I → K) : Prop :=
  Feasible M b w r x ∧ (r = 0 ∨ (Cancels M l ∧ dot l w = 1 ∧ -dot l b = r))

def Optimal (M : I → J → K) (b w : I → K) (r : K) (x : J → K) : Prop :=
  Feasible M b w r x ∧ ∀ t y, Feasible M b w t y → r ≤ t

def HardRay (M : I → J → K) (b w l : I → K) : Prop :=
  Cancels M l ∧ dot l w = 0 ∧ dot l b < 0

def mix {α : Type} (t : K) (a b : α → K) : α → K :=
  fun i => (1-t)*a i + t*b i

variable {M : I → J → K} {b w l : I → K} {r : K} {x : J → K}

theorem weightedBound (hl : Cancels M l) (hx : Feasible M b w r x) :
    0 ≤ dot l b + r * dot l w := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i) (hl.1 i))
  have hz : ∑ i, l i * dot (M i) x = 0 := by
    simp only [dot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hl.2, zero_mul, Finset.sum_const_zero]
  rw [hz] at h
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact h.trans (le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring)))

theorem lowerBound (hl : Cancels M l) (hn : dot l w = 1) (hx : Feasible M b w r x) :
    -dot l b ≤ r := by
  have a := weightedBound hl hx
  rw [hn, mul_one] at a
  exact neg_le_iff_add_nonneg'.mpr a

theorem acceptSound (h : Accept M b w r x l) : Optimal M b w r x := by
  refine ⟨h.1, fun t y hy => ?_⟩
  rcases h.2 with h0 | ⟨hc, hn, hr⟩
  · exact h0.le.trans hy.1
  · exact hr.ge.trans (lowerBound hc hn hy)

theorem hardImpossible (h : HardRay M b w l) : ¬ ∃ t y, Feasible M b w t y := by
  rintro ⟨t,y,hy⟩
  have a := weightedBound h.1 hy
  rw [h.2.1, mul_zero, add_zero] at a
  exact (not_lt_of_ge a) h.2.2

theorem farkasSound (h : Cancels M l) (hb : dot l b < 0) :
    ¬ ∃ y, ∀ i, dot (M i) y ≤ b i := by
  rintro ⟨y,hy⟩
  have ha : Feasible M b (fun _ => 0) 0 y :=
    ⟨le_rfl, fun i => by simpa using hy i⟩
  exact hardImpossible (l := l) ⟨h, by simp [dot], hb⟩ ⟨0,y,ha⟩

omit [Fintype I] in
theorem feasibleUp (h : Feasible M b w r x) (hw : ∀ i, 0 ≤ w i)
    {t : K} (ht : r ≤ t) : Feasible M b w t x := by
  exact ⟨h.1.trans ht, fun i => (h.2 i).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right ht (hw i)) _)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dotMix (a c e : I → K) (t : K) :
    dot a (mix t c e) = (1-t)*dot a c + t*dot a e := by
  unfold dot mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem profileOptimal {c : I → K} {s t : K} {y : J → K}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : Feasible M b w r x) (g : Feasible M c w s y)
    (hl : Cancels M l) (hn : dot l w = 1) (hb : -dot l b = r) (hc : -dot l c = s) :
    Optimal M (mix t b c) w ((1-t)*r+t*s) (mix t x y) := by
  apply acceptSound (l := l)
  constructor
  · constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') h.1) (mul_nonneg ht g.1)
    intro i
    rw [dotMix]
    unfold mix
    have hu := mul_le_mul_of_nonneg_left (h.2 i) (sub_nonneg.mpr ht')
    have hv := mul_le_mul_of_nonneg_left (g.2 i) ht
    exact (add_le_add hu hv).trans (le_of_eq (by ring))
  · right
    refine ⟨hl, hn, ?_⟩
    rw [dotMix, ← hb, ← hc]
    ring

theorem newRightHandSide {c : I → K} {t : K} {y : J → K}
    (hl : Cancels M l) (hn : dot l w = 1) (ha : t < -dot l c) :
    ¬ Feasible M c w t y := by
  exact fun h => not_lt_of_ge (lowerBound hl hn h) ha

omit [Field K] [IsStrictOrderedRing K] in
theorem labelMinimum {α : Type} (branch : α → K → Prop) (lo : K)
    (bound : ∀ a t, branch a t → lo ≤ t)
    (best : ∃ a, branch a lo) (up : ∀ a s t, branch a s → s ≤ t → branch a t)
    (r : K) : (∃ a, branch a r) ↔ lo ≤ r := by
  constructor
  · rintro ⟨a,ha⟩
    exact bound a r ha
  · intro h
    obtain ⟨a,ha⟩ := best
    exact ⟨a,up a lo r ha h⟩

end IntervalCertificates
