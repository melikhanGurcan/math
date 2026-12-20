import IntervalCertificates.ClockSplitSkipCounts

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
/- Three rigid rows isolate the first two pivots from the staircase. -/
inductive Node
  | west | origin | east
  | stair (i : ℕ)
  | lead | rear | mate | vault | spur | twin
  deriving DecidableEq
open Node

variable {m i : ℕ}
def A (m : ℕ) : Finset Node :=
  {west, origin, east, lead, rear, mate, vault, spur, twin} ∪
    (((range (m+1)).filter (fun j => 3 ≤ j)).image stair)

@[simp] theorem westIn (m : ℕ) : west ∈ A m := by simp [A]
@[simp] theorem eastIn (m : ℕ) : east ∈ A m := by simp [A]
@[simp] theorem origIn (m : ℕ) : origin ∈ A m := by simp [A]
@[simp] theorem firstIn (m : ℕ) : lead ∈ A m := by simp [A]
@[simp] theorem secondIn (m : ℕ) : rear ∈ A m := by simp [A]
@[simp] theorem mateIn (m : ℕ) : mate ∈ A m := by simp [A]
@[simp] theorem spurIn (m : ℕ) : spur ∈ A m := by simp [A]
@[simp] theorem bridgeIn (m : ℕ) : vault ∈ A m := by simp [A]
@[simp] theorem twinIn (m : ℕ) : twin ∈ A m := by simp [A]
@[simp] theorem stairIn : stair i ∈ A m ↔ 3 ≤ i ∧ i ≤ m := by
  simp [A, Nat.lt_succ_iff, and_comm]

-- Arguments follow the constructor order of Node.
def s (m : ℕ) : Node → ℝ :=
  Node.rec (motive := fun _ => ℝ) (-box m - 2) 0 11 (fun j => -(j:ℝ))
    10 (-box m - 3) 10 (-box m - 1) 1 (-4)

def w (m : ℕ) : Node → ℝ :=
  Node.rec (motive := fun _ => ℝ) 0 0 0 (fun j => j * power m j)
    (power m 1) (power m 2) 1 (((m:ℝ)-3)*power m 2) (power m 3) 1

def due (m : ℕ) : Node → ℝ :=
  Node.rec (motive := fun _ => ℝ) 0 0 0 (fun j => j) 1 2 2 m 5 m

def a (m : ℕ) (u : Node) := w m u * due m u

def b (m : ℕ) : Node → ℝ
  | west | origin | east => 0
  | _ => box m

def point (u : Node) := u = west ∨ u = origin ∨ u = east

theorem large (hm : 6 ≤ m) : 6 ≤ (m:ℝ) := by exact_mod_cast hm

theorem tall (hm : 6 ≤ m) : (m:ℝ) ≤ box m := by
  simpa [power] using Merged.floorBound (show 1 ≤ m by omega) (le_refl m)

theorem weights (hm : 6 ≤ m) (u : Node) : 0 ≤ w m u := by
  cases u <;> simp only [w] <;> try first | positivity | exact (powPos _ _).le
  · exact mul_nonneg (Nat.cast_nonneg _) (powPos _ _).le
  · exact mul_nonneg (by linarith only [large hm]) (powPos _ _).le

theorem minUpper (m : ℕ) (u : Node) : 0 ≤ b m u := by
  cases u <;> simp [b,sizeNonneg]

theorem roof (hm : 6 ≤ m) {u} (hu : u ∈ A m) : a m u ≤ box m := by
  have q : ∀ i, (m:ℝ) * power m i ≤ box m := by
    intro i
    unfold box power
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (by linarith only [large hm]))
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m i)) (by positivity) (by positivity)
  have hi := large hm
  cases u with
  | stair i =>
    simpa only [a,w,due,mul_right_comm] using Mirror.roof (stairIn.mp hu).2
  | vault =>
    have l : (m:ℝ)*(m-3) ≤ (m:ℝ)*m := by linarith
    have h := mul_le_mul l (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (Nat.sub_le m 2))
      (by positivity) (by positivity)
    simp only [a, w, due, box, power]
    linarith only [h]
  | lead | rear | spur =>
    simp only [a,w,due]
    first
    | linarith only [q 1,mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (powPos m 1).le]
    | linarith only [q 2,mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) (powPos m 2).le]
    | linarith only [q 3,mul_nonneg (show 0 ≤ (m:ℝ)-5 by linarith) (powPos m 3).le]
  | _ => simp only [a,w,due]; linarith only [hi,tall hm]

theorem start (hm : 6 ≤ m) :
    ready (A m) (a m) (b m) (s m) (w m) (-box m) (box m) 0 := by
  refine ⟨zeroCertified _ _ _ _ _ _ _,edgePass ?_⟩
  intro u hu v hv
  have h := roof hm hu
  have nn := sizeNonneg m
  have ng := neg_nonpos.mpr nn
  by_cases vp : point v
  · by_cases up : point u
    · refine ⟨0,ng,nn,?_⟩
      rcases up with rfl|rfl|rfl <;> simpa [a,w] using minUpper m v
    have gap : s m u + 1 ≤ s m v ∨ s m v + 1 ≤ s m u := by
      have big := tall hm
      have six := large hm
      cases u <;> simp [point] at up
      all_goals
        try obtain ⟨lo,hi⟩ := stairIn.mp hu; have h1 : (3:ℝ) ≤ _ := Nat.cast_le.mpr lo
      all_goals
        try have h2 := Nat.cast_le (α := ℝ) |>.mpr hi
      all_goals rcases vp with rfl|rfl|rfl <;> simp only [s] <;> first | left;linarith | right;linarith
    rcases gap with l|l
    · exact ⟨box m,ng.trans nn,le_rfl,by linarith only [h,minUpper m v,mul_le_mul_of_nonneg_right l nn]⟩
    exact ⟨-box m,le_rfl,ng.trans nn,by linarith only [h,minUpper m v,mul_le_mul_of_nonneg_right l nn]⟩
  refine ⟨0,ng,nn,?_⟩
  cases v <;> simp [point] at vp
  all_goals simpa only [b,mul_zero,add_zero] using h

theorem fit (hm : 6 ≤ m) :
    restored (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m := by
  refine ⟨Nat.cast_nonneg _,0,0,neg_nonpos.mpr (sizeNonneg m),sizeNonneg m,?_⟩
  intro u hu
  simp only [hit,mul_zero,add_zero]
  refine ⟨?_,add_nonneg (minUpper m u) (mul_nonneg (weights hm u) (Nat.cast_nonneg _))⟩
  have d : due m u ≤ m := by
    cases u with
    | stair i => exact Nat.cast_le.mpr (stairIn.mp hu).2
    | _ => simp only [due]; linarith only [large hm]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left d (weights hm u))

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
