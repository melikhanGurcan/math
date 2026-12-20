import IntervalCertificates.ClockSplitSkipGroup

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Skip
open Finset Stair
noncomputable section
open Node

variable {m i j : ℕ}

theorem onlyRight {u} (h : s m zero < s m u) : u = last := by
  cases u with
  | mid i => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) i]
  | other => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) m]
  | zero => exact (lt_irrefl _ h).elim
  | twin => norm_num [s] at h
  | last => rfl

theorem firstJump (hm : 3 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (mid 1) zero) 0 (7/3) := by
  have l : 1 ≤ m := by omega
  have hz : s m zero < s m last := by norm_num [s]
  have hi := inMid.mpr (show 1 ≤ 1 ∧ 1 ≤ m from ⟨le_rfl,l⟩)
  have eq : lower (a m) (b m) (s m) (mid 1) zero last =
      rate (s m) (w m) (mid 1) zero last*(7/3) := by
    simp only [lower,rate,a,b,w,s,Nat.cast_one]
    linarith
  refine ⟨by norm_num,?_,_,_,⟨last,inLast m,Or.inr ⟨hz,rfl,rfl⟩⟩,?_,eq⟩
  · rintro _ _ ⟨u,hu,(⟨lt,rfl,rfl⟩|⟨lt,rfl,rfl⟩)⟩
    · have ok := allUpper lt (middle le_rfl l).2
      have nonneg := positiveRates (L := -box m) (U := box m)
        (fun v (_ : v ∈ A m) => weights m v)
        (cutLine (a := a m) (b := b m) hi (inZero m) (middle le_rfl l).2
          ⟨u,hu,Or.inl ⟨lt,rfl,rfl⟩⟩)
      exact ok.trans (mul_le_mul_of_nonneg_left (by norm_num) nonneg)
    obtain rfl := onlyRight lt
    exact eq.le
  simp only [rate,s,w,Nat.cast_one]
  linarith only [powPos m 1]

theorem strictGap (d : ℕ) : 3*((d:ℝ)+1)+2 < 2*3^(d+1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ (3:ℝ) (d+1),Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α := ℝ) d]

theorem afterSkip (hm : 3 ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m) (7/3) ((2/3)*power m 3) (mid 3) zero := by
  have broad := broadPower hm
  have small := boxContains (show 1 ≤ m by omega) 3
  have pos := powPos m 3
  refine chosenAt hm (by norm_num at broad; linarith only [broad,pos]) (by norm_num)
    hm (by norm_num) (by positivity) (by linarith only [small,pos]) ?_ ?_
  · norm_num
  intro i _ im
  rcases lt_trichotomy i 3 with h|e|h
  · have le : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
    have neg := mul_nonpos_of_nonpos_of_nonneg
      (show (i:ℝ)-7/3 ≤ 0 by linarith only [le]) (powPos m i).le
    have lt := neg.trans_lt (show 0 < (2/3:ℝ)*power m 3 by positivity)
    exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  · subst i
    norm_num
  obtain ⟨d,hd⟩ : ∃ d, i = 3+(d+1) := ⟨i-4,by omega⟩
  have eq : (i:ℝ) = 3+((d:ℝ)+1) := by exact_mod_cast hd
  have e : power m 3 = 3^(d+1)*power m i := by
    unfold power
    rw [← pow_add,show d+1+(m-i) = m-3 by omega]
  have g : (i:ℝ)-7/3 < (2/3)*3^(d+1) := by linarith only [eq,strictGap d]
  have lt : ((i:ℝ)-7/3)*power m i < (2/3)*power m 3 := by
    rw [e,← mul_assoc]
    exact mul_lt_mul_of_pos_right g (powPos _ _)
  exact ⟨lt.le,fun eq' => (lt.ne eq').elim⟩

theorem laterJump (hj : 3 ≤ j) (jm : j ≤ m) {r : ℝ} (lt : r < j) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (mid j) zero) r j := by
  have one : 1 ≤ j := by omega
  obtain ⟨d,t,c,_,_,_,p,e⟩ := witness one jm
  refine ⟨lt,?_,d,t,c,p,e⟩
  rintro _ _ ⟨u,_,(⟨l,rfl,rfl⟩|⟨h,rfl,rfl⟩)⟩
  · exact allUpper l (middle one jm).2
  obtain rfl := onlyRight h
  have three : 3 ≤ (j:ℝ) := by exact_mod_cast hj
  have gap := mul_le_mul_of_nonneg_right three
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (powPos m 1).le)
  simp only [lower,rate,s,w,a,b]
  linarith only [gap]

theorem firstChoice (hm : 3 ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m) 0 (power m 1) (mid 1) zero := by
  simpa using chosen hm le_rfl (show 1 ≤ m by omega)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Skip
