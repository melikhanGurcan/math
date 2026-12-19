import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Minimum support for a chain of pentagons sharing entire pairs of rows. -/

namespace IntervalCertificates.Pentagons
noncomputable section

/-- Contribution of a single nonnegative weight to its support size. -/
def bit (x : ℝ) : ℕ := if 0 < x then 1 else 0

/-- The two cancellation equations at one pentagon. -/
def link (a b c d e : ℝ) : Prop :=
  a + b - c - d + e = 0 ∧ 2*b + c - d - 2*e = 0

/-- Enumerate the support and total mass of all nonnegative cancellations,
    including the zero cancellation. The suffix owns the shared pair (c,d).
    There are no other independent row weights in the two-column block. -/
inductive Chain : ℕ → ℝ → ℝ → ℕ → ℝ → Prop
  | done {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Chain 0 a b (bit a + bit b) (a+b)
  | step {n k : ℕ} {a b c d e w : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
      (h : link a b c d e) (tail : Chain n c d k w) :
      Chain (n+1) a b (bit a + bit b + bit e + k) (a+b+e+w)

def attainable (m k : ℕ) : Prop := ∃ a b, Chain m a b k 1

variable {n k : ℕ} {a b c d e w : ℝ}

private theorem scaledBit (x t : ℝ) (ht : 0 < t) : bit (t*x) = bit x := by
  by_cases h : 0 < x
  · simp [bit, h, mul_pos ht h]
  · have hx : t*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)
    simp [bit,h,not_lt.mpr hx]

theorem Chain.scale (h : Chain n a b k w) (t : ℝ) (ht : 0 < t) :
    Chain n (t*a) (t*b) k (t*w) := by
  induction h with
  | @done a b ha hb =>
    simpa only [scaledBit a t ht,scaledBit b t ht,mul_add] using
      (Chain.done (mul_nonneg ht.le ha) (mul_nonneg ht.le hb))
  | @step n k a b c d e w ha hb he h tail ih =>
    have hp : link (t*a) (t*b) (t*c) (t*d) (t*e) := by
      constructor
      · linarith only [congrArg (fun x => t*x) h.1]
      · linarith only [congrArg (fun x => t*x) h.2]
    simpa only [scaledBit a t ht,scaledBit b t ht,scaledBit e t ht,mul_add] using
      (Chain.step (mul_nonneg ht.le ha) (mul_nonneg ht.le hb)
        (mul_nonneg ht.le he) hp ih)

private theorem positivePair (h : Chain n a b k w) :
    0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ w ∧ (0 < w → 0 < a+b) := by
  induction h with
  | done ha hb => exact ⟨ha,hb,le_rfl,id⟩
  | @step n k a b c d e w ha hb he h tail ih =>
    obtain ⟨hc,hd,hw,hm⟩ := ih
    refine ⟨ha,hb,by linarith,?_⟩
    intro hp
    by_cases ht : 0 < w
    · have hu := hm ht
      linarith [h.1,h.2]
    · linarith [h.1,h.2]

/-- A support potential depending only on the current shared pair. -/
def potential (a b : ℝ) : ℕ := 1 + bit a + 2*bit b

theorem localBound (_ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hc : 0 ≤ c) (_hd : 0 ≤ d) (h : link a b c d e) (hp : 0 < a+b) :
    5 + potential a b ≤ 3*(bit a + bit b + bit e) + potential c d := by
  have hq : 0 < c+d := by linarith [h.1]
  have pos (u v : ℝ) (hu : 0 < u+v) : 1 ≤ bit u + bit v := by
    by_cases h : 0 < u
    · simp only [bit,h,if_true]; omega
    · have hv : 0 < v := by linarith
      simp only [bit,hv,if_true]; omega
  have hin := pos _ _ hp
  have hout := pos _ _ hq
  unfold potential
  rcases he.eq_or_lt with h0|hplus
  · have ha' : 0 < a := by linarith [h.1,h.2]
    have hd' : 0 < d := by linarith [h.1,h.2]
    have hmid : 0 < b+c := by linarith [h.1,h.2]
    have hj := pos _ _ hmid
    have pa : bit a = 1 := by simp [bit,ha']
    have pd : bit d = 1 := by simp [bit,hd']
    omega
  · have pe : bit e = 1 := by simp [bit,hplus]
    omega

theorem Chain.lower (h : Chain n a b k w) (hw : 0 < w) :
    5*n + potential a b ≤ 3*k := by
  induction h with
  | @done a b ha hb =>
    unfold potential
    by_cases h : 0 < a
    · have pa : bit a = 1 := by simp [bit,h]
      omega
    · have hp : 0 < b := by linarith
      have pb : bit b = 1 := by simp [bit,hp]
      omega
  | @step n k a b c d e w ha hb he h tail ih =>
    have hp := (positivePair (Chain.step ha hb he h tail)).2.2.2 hw
    obtain ⟨hc,hd,hs,hh⟩ := positivePair tail
    have hw' : 0 < w := by linarith [h.1]
    have h1 := ih hw'
    have h2 := localBound ha hb he hc hd h hp
    omega

theorem supportLower (h : attainable n k) : (5*n+4)/3 ≤ k := by
  obtain ⟨a,b,H⟩ := h
  have hpos : 0 < a+b := (positivePair H).2.2.2 (by norm_num)
  have L := H.lower (by norm_num)
  unfold potential at L
  by_cases ha : 0 < a
  · have h1 : bit a = 1 := by simp [bit,ha]
    omega
  · have hb : 0 < b := by linarith
    have h1 : bit b = 1 := by simp [bit,hb]
    omega

/-- Prepend the transition A to C. -/
private theorem ac {t : ℝ} (ht : 0 < t) (h : Chain n (t/2) (t/2) k w) :
    Chain (n+1) t 0 (1+k) (t+w) := by
  have hp : link t 0 (t/2) (t/2) 0 := by constructor <;> ring
  simpa [bit,ht] using Chain.step ht.le le_rfl le_rfl hp h

/-- Prepend the transition C to B. -/
private theorem cb {t : ℝ} (ht : 0 < t) (h : Chain n 0 t k w) :
    Chain (n+1) (t/2) (t/2) (2+k) (t+w) := by
  have hp : link (t/2) (t/2) 0 t 0 := by constructor <;> ring
  have hh : 0 < t/2 := by linarith
  have hsum : t/2+t/2 = t := by ring
  simpa [bit,hh,hsum] using Chain.step hh.le hh.le le_rfl hp h

/-- Prepend the transition B to A. -/
private theorem ba {t : ℝ} (ht : 0 < t) (h : Chain n (4*t) 0 k w) :
    Chain (n+1) 0 t (2+k) (4*t+w) := by
  have hp : link 0 t (4*t) 0 (3*t) := by constructor <;> ring
  have hh : 0 < 3*t := by linarith
  have hsum : t+3*t = 4*t := by ring
  simpa [bit,ht,hh,hsum] using Chain.step le_rfl ht.le hh.le hp h

private theorem witness : ∀ (m : ℕ) (t : ℝ), 0 < t →
    ∃ w, 0 < w ∧ Chain m t 0 ((5*m+4)/3) w
  | 0, t, ht => by
    refine ⟨t,ht,?_⟩
    simpa [bit,ht] using Chain.done ht.le (show (0 : ℝ) ≤ 0 from le_rfl)
  | 1, t, ht => by
    have hlt : 0 < 2*t := by linarith
    have hp : link t 0 (2*t) 0 t := by constructor <;> ring
    refine ⟨t+t+(2*t),by linarith,?_⟩
    simpa [bit,ht,hlt] using
      Chain.step ht.le le_rfl ht.le hp (Chain.done hlt.le le_rfl)
  | 2, t, ht => by
    have tail : Chain 0 0 t 1 t := by
      simpa [bit,ht] using Chain.done (show (0 : ℝ) ≤ 0 from le_rfl) ht.le
    exact ⟨_,by linarith,ac ht (cb ht tail)⟩
  | m+3, t, ht => by
    obtain ⟨w,hw,h⟩ := witness m (4*t) (by linarith)
    have hs : (5*(m+3)+4)/3 = 1+(2+(2+(5*m+4)/3)) := by omega
    rw [hs]
    exact ⟨_,by linarith,ac ht (cb ht (ba ht h))⟩

theorem exactMinimum (m : ℕ) :
    attainable m ((5*m+4)/3) ∧ ∀ k, attainable m k → (5*m+4)/3 ≤ k := by
  refine ⟨?_, fun _ h => supportLower h⟩
  obtain ⟨w,hw,h⟩ := witness m 1 (by norm_num)
  have hn := h.scale w⁻¹ (inv_pos.mpr hw)
  rw [inv_mul_cancel₀ hw.ne'] at hn
  exact ⟨_,_,hn⟩

/-- On every sixth chain the excess over ceiling of the fractional bound
    grows by one. Here both quotients are natural-number divisions. -/
theorem everySix (k : ℕ) :
    (5*(6*k)+4)/3 = ((3*(6*k)+2)+1)/2 + k := by omega

open Finset
/-- Row labels. The summands are respectively A, B and E rows. -/
abbrev Row (m : ℕ) := Fin (m+1) ⊕ Fin (m+1) ⊕ Fin m
variable {m : ℕ}
def A (i : Fin (m+1)) : Row m := Sum.inl i
def B (i : Fin (m+1)) : Row m := Sum.inr (Sum.inl i)
def E (i : Fin m) : Row m := Sum.inr (Sum.inr i)

/-- The explicit hypergraph. Its interpretation as all minimal improving
    row deletions of the linear system is justified in the written proof. -/
inductive Cut (m : ℕ) : Finset (Row m) → Prop
  | vertical (i : Fin (m+1)) : Cut m {A i, B i}
  | across (i : Fin m) : Cut m {B i.castSucc, A i.succ}
  | near (i : Fin m) : Cut m {A i.castSucc, E i}
  | far (i : Fin m) : Cut m {B i.succ, E i}
  | triple (i j k : Fin m) (h : i.val+1 = j.val) (g : j.val+1 = k.val) :
      Cut m {E i, E j, E k}

private theorem two {d : Finset (Row m)} (h : Cut m d) : 2 ≤ d.card := by
  cases h with
  | triple i j k h g =>
      have hij : i ≠ j := by omega
      have hjk : j ≠ k := by omega
      have hik : i ≠ k := by omega
      simp [E,hij,hjk,hik]
  | _ => simp [A,B,E]

def packed (m : ℕ) (p : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : I → Finset (Row m)) (w : I → ℝ),
    (∀ i, Cut m (D i)) ∧ (∀ i, 0 ≤ w i) ∧
    (∀ v : Row m, (∑ i, if v ∈ D i then w i else 0) ≤ 1) ∧ (∑ i, w i) = p

theorem packUpper {p : ℝ} (h : packed m p) : p ≤ (3*(m : ℝ)+2)/2 := by
  obtain ⟨I,inst,D,w,hd,hw,cap,rfl⟩ := h
  have bound : 2 * ∑ i, w i ≤ (3*(m : ℝ)+2) := by
    calc
      _ ≤ ∑ i, ∑ v : Row m, if v ∈ D i then w i else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [← sum_filter]
        have hg : (univ.filter (fun v => v ∈ D i)) = D i := by ext; simp
        rw [hg, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hw i)
        exact_mod_cast two (hd i)
      _ ≤ ∑ _v : Row m, (1 : ℝ) := by
        rw [sum_comm]
        exact sum_le_sum (fun v _ => cap v)
      _ = _ := by simp [Row]; ring
  linarith

abbrev Perimeter (m : ℕ) := Bool ⊕ Fin m ⊕ Fin m ⊕ Fin m

def boundary : Perimeter m → Finset (Row m)
  | .inl false => {A 0, B 0}
  | .inl true => {A (Fin.last m), B (Fin.last m)}
  | .inr (.inl i) => {B i.castSucc, A i.succ}
  | .inr (.inr (.inl i)) => {A i.castSucc, E i}
  | .inr (.inr (.inr i)) => {B i.succ, E i}

private theorem boundaryCut (i : Perimeter m) : Cut m (boundary i) := by
  rcases i with (_|_)|i|i|i
  · exact Cut.vertical _
  · exact Cut.vertical _
  · exact Cut.across _
  · exact Cut.near _
  · exact Cut.far _

private theorem firstLast {n : ℕ} (i : Fin (n+1)) :
    ((if i = 0 then (1/2 : ℝ) else 0) +
       ∑ j : Fin n, if i = j.succ then (1/2 : ℝ) else 0) = 1/2 ∧
    ((if i = Fin.last n then (1/2 : ℝ) else 0) +
       ∑ j : Fin n, if i = j.castSucc then (1/2 : ℝ) else 0) = 1/2 := by
  have h := Fintype.sum_ite_eq i (fun _ => (1/2 : ℝ))
  constructor
  · rw [Fin.sum_univ_succ] at h
    exact h
  · rw [Fin.sum_univ_castSucc,add_comm] at h
    exact h

theorem boundaryLoad (v : Row m) :
    (∑ i : Perimeter m, if v ∈ boundary i then (1/2 : ℝ) else 0) = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sum_type,
      Fintype.sum_sum_type]
  rcases v with i|i|i
  · simp [boundary,A,B,E]
    linarith [(firstLast i).1,(firstLast i).2]
  · simp [boundary,A,B,E]
    linarith [(firstLast i).1,(firstLast i).2]
  · simp [boundary,A,B,E]
    norm_num

theorem exactFractional (m : ℕ) :
    packed m ((3*(m : ℝ)+2)/2) ∧ ∀ p, packed m p → p ≤ (3*(m : ℝ)+2)/2 := by
  refine ⟨?_,fun _ h => packUpper h⟩
  refine ⟨Perimeter m,inferInstance,boundary,fun _ => 1/2,boundaryCut,
    fun _ => by norm_num,fun v => (boundaryLoad v).le,?_⟩
  simp [Perimeter]
  ring

end
end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.exactFractional
#print axioms IntervalCertificates.Pentagons.exactMinimum
#print axioms IntervalCertificates.Pentagons.everySix
