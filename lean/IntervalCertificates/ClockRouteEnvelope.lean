import IntervalCertificates.ClockRouteBatch

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node

variable {m j i : ℕ} {u v : Node}

def leftRow (j : ℕ) : Node := if j = 1 then lead else if j = 2 then rear else stair j
def rightRow (j : ℕ) : Node := if j = 1 then east else if j = 2 then west else origin

theorem leftStair (hj : 3 ≤ j) : leftRow j = stair j := by
  simp [leftRow,show j ≠ 1 by omega, show j ≠ 2 by omega]

theorem rightStair (hj : 3 ≤ j) : rightRow j = origin := by
  simp [rightRow,show j ≠ 1 by omega, show j ≠ 2 by omega]

theorem points (m : ℕ) (j : ℕ) : rightRow j ∈ A m ∧
    b m (rightRow j) = 0 ∧ w m (rightRow j) = 0 := by
  unfold rightRow; split
  · simp [b,w]
  split <;> simp [b,w]

theorem lineAt (hj : 1 ≤ j) (jm : j ≤ m) :
    leftRow j ∈ A m ∧ s m (leftRow j) < s m (rightRow j) ∧
    due m (leftRow j) = j ∧
    w m (leftRow j) = (s m (rightRow j) - s m (leftRow j))*power m j := by
  by_cases one : j = 1
  · subst j; norm_num [leftRow,rightRow,s,due,w]
  by_cases two : j = 2
  · subst j; norm_num [leftRow,rightRow,s,due,w]
  have t : 3 ≤ j := by omega
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [leftStair t,rightStair t]
  simp [t,jm,s,due,w,jpos]

theorem closest (hm : 6 ≤ m) (hj : 1 ≤ j) (jm : j ≤ m)
    (vp : point v) (uv : s m (leftRow j) < s m v) :
    v = rightRow j ∨ s m (rightRow j) < s m v := by
  have hi := Nat.cast_le (α := ℝ) |>.mpr jm
  have bnd := tall hm
  have big := large hm
  by_cases one : j = 1
  · subst j
    rcases vp with rfl|rfl|rfl
    · norm_num [leftRow,s] at uv; linarith
    · norm_num [leftRow,s] at uv
    · left; rfl
  by_cases two : j = 2
  · subst j
    rcases vp with rfl|rfl|rfl
    · left; rfl
    · right; change -box m - 2 < 0; linarith
    · right; change -box m - 2 < 11; linarith
  have t : 3 ≤ j := by omega
  rw [leftStair t] at uv
  rw [rightStair t]
  rcases vp with rfl|rfl|rfl
  · simp only [s] at uv; linarith
  · left; rfl
  · right; norm_num [s]

theorem principal (hm : 6 ≤ m)
    (hi : 1 ≤ i) (im : i ≤ m) (vp : point v) (uv : s m (leftRow i) < s m v) :
    a m (leftRow i)-w m (leftRow i)*((j:ℝ)-1) ≤ (s m v-s m (leftRow i))*power m j ∧
    (a m (leftRow i)-w m (leftRow i)*((j:ℝ)-1) = (s m v-s m (leftRow i))*power m j →
     leftRow i = leftRow j ∧ v = rightRow j) := by
  obtain ⟨_,sl,ed,wt⟩ := lineAt hi im
  have gap := sub_pos.mpr sl
  obtain ⟨e,uniq⟩ := envelope im j
  have prod := mul_le_mul_of_nonneg_left e gap.le
  simp only [a,ed,wt]
  rcases closest hm hi im vp uv with eq|lt
  · subst v
    refine ⟨by linarith only [prod],fun f => ?_⟩
    have q : ((i:ℝ)-j+1)*power m i = power m j := by
      apply mul_left_cancel₀ gap.ne'
      linarith only [f]
    rw [uniq q]
    exact ⟨rfl,rfl⟩
  have g := mul_pos (sub_pos.mpr lt) (powPos m j)
  exact ⟨by linarith only [prod,g],fun f => by exfalso; linarith only [f,prod,g]⟩

theorem bonus (hm : 6 ≤ m) (hj : 1 ≤ j) :
    power m 3 * (6-(j:ℝ)) < 10*power m j := by
  by_cases t : j ≤ 3
  · have le : power m 3 ≤ power m j :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left t m)
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [le,powPos m j,mul_nonneg (powPos m 3).le (sub_nonneg.mpr h)]
  by_cases f : j = 4
  · subst j
    have h : power m 3 = 3*power m 4 := by
      unfold power
      rw [show m-3=m-4+1 by omega,pow_succ,mul_comm]
    norm_num; linarith only [h,powPos m 4]
  by_cases e : j = 5
  · subst j
    have h : power m 3 = 9*power m 5 := by
      unfold power
      rw [show m-3=m-5+2 by omega,pow_add]
      linarith
    norm_num; linarith only [h,powPos m 5]
  have h : 6 ≤ (j:ℝ) := by exact_mod_cast (show 6 ≤ j by omega)
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (powPos m 3).le
    (sub_nonpos.mpr h)) (by linarith only [powPos m j])


end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
