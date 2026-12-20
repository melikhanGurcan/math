import IntervalCertificates.PairedRatioTest
import Mathlib.Data.Fintype.Prod

/- Finite partitions of closed intervals. Neighbouring pieces are
   permitted to use different certificates at a shared endpoint. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

inductive Split (P : ℝ → ℝ → Prop) : ℝ → ℝ → Prop
  | leaf {l u} : l ≤ u → P l u → Split P l u
  | join {l x u} : Split P l x → Split P x u → Split P l u

variable {P Q : ℝ → ℝ → Prop} {l u r : ℝ}

theorem ordered (s : Split P l u) : l ≤ u := by
  induction s with
  | leaf h => exact h
  | join _ _ a b => exact a.trans b

theorem refineSplit (s : Split P l u)
    (f : ∀ x y, l ≤ x → x ≤ y → y ≤ u → P x y → Split Q x y) : Split Q l u := by
  induction s with
  | leaf h a => exact f _ _ le_rfl h le_rfl a
  | join a b i j =>
    exact .join (i fun x y hx hy hu => f x y hx hy (hu.trans (ordered b)))
      (j fun x y hx hy hu => f x y ((ordered a).trans hx) hy hu)

theorem atSplit (s : Split P l u) (a : l ≤ r) (b : r ≤ u) :
    ∃ x y, x ≤ r ∧ r ≤ y ∧ P x y := by
  induction s with
  | leaf _ h => exact ⟨_,_,a,b,h⟩
  | @join l x u _ _ i j =>
    rcases le_total r x with c|c
    · exact i a c
    exact j c b

variable {ι : Type*}

theorem cutOne (h : l ≤ u) (x : ℝ) : Split (fun a b => x ≤ a ∨ b ≤ x) l u := by
  rcases le_total x l with a|a
  · exact .leaf h (.inl a)
  rcases le_total u x with b|b
  · exact .leaf h (.inr b)
  exact .join (.leaf a (.inr le_rfl)) (.leaf b (.inl le_rfl))

theorem cutList (h : l ≤ u) (s : Finset ι) (f : ι → ℝ) :
    Split (fun a b => ∀ i ∈ s, f i ≤ a ∨ b ≤ f i) l u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .leaf h (by simp)
  | @insert i s _ ih =>
    refine refineSplit ih (fun x y _ e _ p => ?_)
    refine refineSplit (cutOne e (f i)) (fun a b ha hab hb c => .leaf hab ?_)
    intro j hj
    rcases mem_insert.mp hj with rfl|jmem
    · exact c
    exact (p j jmem).imp (fun k => k.trans ha) (fun k => hb.trans k)

theorem cutAll [Fintype ι] (h : l ≤ u) (f : ι → ℝ) :
    Split (fun a b => ∀ i, f i ≤ a ∨ b ≤ f i) l u :=
  refineSplit (cutList h univ f) fun _ _ _ e _ p => .leaf e (fun i => p i (mem_univ i))

structure Line where
  c : ℝ
  d : ℝ

def val (p : Line) (x : ℝ) := p.c + p.d*x
def cross (p q : Line) : ℝ := (q.c - p.c)/(p.d - q.d)
def Below (p q : Line) (a b : ℝ) : Prop := ∀ x, a ≤ x → x ≤ b → val p x ≤ val q x

/-- An ordered comparison throughout a closed cell, including ties. -/
theorem compareLines (p q : Line) (a b : ℝ) (h : cross p q ≤ a ∨ b ≤ cross p q) :
    Below p q a b ∨ Below q p a b := by
  unfold Below val
  by_cases e : p.d = q.d
  · rcases le_total p.c q.c with m|m
    · left; intro x _ _; rw [e]; linarith
    right; intro x _ _; rw [e]; linarith
  have eq : cross p q * (p.d - q.d) = q.c - p.c := div_mul_cancel₀ _ (sub_ne_zero.mpr e)
  rcases h with g|g <;> rcases le_total p.d q.d with d|d
  · left; intro x hx _
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (g.trans hx)) (sub_nonpos.mpr d)]
  · right; intro x hx _
    linarith [mul_nonneg (sub_nonneg.mpr (g.trans hx)) (sub_nonneg.mpr d)]
  · right; intro x _ hx
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.trans g)) (sub_nonpos.mpr d)]
  left; intro x _ hx
  linarith [mul_nonneg (sub_nonneg.mpr (hx.trans g)) (sub_nonneg.mpr d)]

theorem orderLines [Fintype ι] (h : l ≤ u) (f : ι → Line) :
    Split (fun a b => ∀ i j, Below (f i) (f j) a b ∨ Below (f j) (f i) a b) l u :=
  refineSplit (cutAll h (fun t : ι × ι => cross (f t.1) (f t.2)))
    fun a b _ e _ p => .leaf e (fun i j => compareLines _ _ a b (p (i,j)))

/-- A finite nonempty family under a total transitive relation has a least element. -/
theorem leastOn (s : Finset ι) (hs : s.Nonempty) (R : ι → ι → Prop)
    (cmp : ∀ i j, R i j ∨ R j i) (tr : ∀ i j k, R i j → R j k → R i k) :
    ∃ i ∈ s, ∀ j ∈ s, R i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    have self (x : ι) : R x x := (cmp x x).elim id id
    by_cases e : s.Nonempty
    · obtain ⟨j,m,best⟩ := ih e
      rcases cmp i j with h|h
      · refine ⟨i,mem_insert_self _ _,fun k hk => ?_⟩
        rcases mem_insert.mp hk with rfl|v
        · exact self _
        exact tr i j k h (best k v)
      refine ⟨j,mem_insert_of_mem m,fun k hk => ?_⟩
      rcases mem_insert.mp hk with rfl|v
      · exact h
      exact best k v
    refine ⟨i,mem_insert_self _ _,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|v
    · exact self _
    exact (e ⟨k,v⟩).elim

end
end IntervalCertificates.Acoustic.Paired.Ratio
