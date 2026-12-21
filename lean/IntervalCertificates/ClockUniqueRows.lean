import Mathlib.Data.Fintype.Basic
import IntervalCertificates.ClockSplitPolicy

/- The thirteen integer rows are the m = 6 instance after scaling both
   time and clock by mH. Row numbers are zero-based. All finite checks
   reduce in the kernel over integers, with casts to the real model. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
open Finset
noncomputable section

abbrev I := Fin 13
def A : Finset I := univ
def box : ℤ := 4132485216
def tab : I → ℤ × ℤ × ℤ × ℤ
  | 0 => (0,0,-52488,0)
  | 1 => (0,0,0,0)
  | 2 => (0,0,52488,0)
  | 3 => (76527504,box,26244,38263752)
  | 4 => (-box,0,26245,38265210)
  | 5 => (25509168,box,-52489,12754584)
  | 6 => (229582512,box,-52487,38263752)
  | 7 => (38263752,box,-3,12754584)
  | 8 => (21257640,box,1,4251528)
  | 9 => (5668704,box,-26244,944784)
  | 10 => (-box,0,-26243,472410)
  | 11 => (11809800,box,-5,2361960)
  | 12 => (5668704,box,-6,944784)

def lo (i : I) := (tab i).1
def hi (i : I) := (tab i).2.1
def slope (i : I) := (tab i).2.2.1
def wt (i : I) := (tab i).2.2.2
def a (i : I) : ℝ := lo i
def b (i : I) : ℝ := hi i
def s (i : I) : ℝ := slope i
def w (i : I) : ℝ := wt i
def U : ℝ := box

theorem mem (i : I) : i ∈ A := mem_univ i
theorem up : 0 ≤ U := by norm_num [U,box]
theorem span : -U ≤ U := (neg_nonpos.mpr up).trans up

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

theorem distinct : Function.Injective s := by
  have ok : ∀ i j : I, slope i = slope j → i = j := by decide +kernel
  intro i j e
  apply ok
  unfold s at e
  exact_mod_cast e

theorem positive : ∀ i ∈ A, 0 ≤ w i := by
  have ok : ∀ i, 0 ≤ wt i := by decide +kernel
  intro i _
  unfold w
  exact_mod_cast ok i

theorem start : ready A a b s w (-U) U 0 := by
  have ok : ∀ i j : I,
      lo i - hi j + (slope i - slope j)*(if slope i < slope j then box else -box) ≤ 0 :=
    by decide +kernel
  refine ⟨zeroCertified .., ?_⟩
  rintro _ _ ⟨i,_,j,_,rfl,rfl⟩
  rw [mul_zero]
  unfold gap edge a b s U
  have h := ok i j
  by_cases e : slope i < slope j
  · rw [if_pos e] at h
    rw [if_pos (by exact_mod_cast e : (slope i:ℝ) < slope j)]
    exact_mod_cast h
  rw [if_neg e] at h
  rw [if_neg (by exact_mod_cast e : ¬(slope i:ℝ) < slope j)]
  exact_mod_cast h

theorem fit : restored A a b s w (-U) U 6 := by
  have ok : ∀ i : I, lo i - wt i*6 ≤ 0 ∧ 0 ≤ hi i + wt i*6 := by decide +kernel
  refine ⟨by norm_num,0,0,neg_nonpos.mpr up,up,?_⟩
  intro i _
  change a i-w i*6+s i*0 ≤ 0 ∧ 0 ≤ b i+w i*6+s i*0
  simp only [a,b,w,mul_zero,add_zero]
  exact_mod_cast ok i

def Piv (r x : ℤ) (p q : I) :=
  selects A a b s w (-U) r x p q

theorem pinInt {r x : ℤ} {p q : I}
    (eq : -box ≤ x ∧ slope p < slope q ∧
      lo p-wt p*r+slope p*x = hi q+wt q*r+slope q*x)
    (all : ∀ i k : I, slope i < slope k →
      lo i-wt i*r+slope i*x ≤ hi k+wt k*r+slope k*x ∧
      (lo i-wt i*r+slope i*x = hi k+wt k*r+slope k*x → i = p ∧ k = q)) :
    Piv r x p q := by
  apply pin (mem p) (mem q)
  · unfold U
    exact_mod_cast eq.1
  · unfold tight a b s w
    beta_reduce
    exact_mod_cast eq.2
  intro i _ k _ lt
  unfold a b s w
  unfold s at lt
  exact_mod_cast all i k (by exact_mod_cast lt)

theorem p0 : Piv 0 76527504 3 4 := pinInt (by decide) (by decide +kernel)
theorem p1 : Piv 1 12754584 5 0 := pinInt (by decide) (by decide +kernel)
theorem p2 : Piv 2 4251528 7 1 := pinInt (by decide) (by decide +kernel)
theorem p3 : Piv 3 1417122 9 10 := pinInt (by decide) (by decide +kernel)
theorem p4 : Piv 4 472392 11 1 := pinInt (by decide) (by decide +kernel)
theorem p5 : Piv 5 157464 12 1 := pinInt (by decide) (by decide +kernel)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
