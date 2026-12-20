import IntervalCertificates.ClockSplitGroup

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
open Finset Stair
noncomputable section
open Row

variable {m j i : ℕ}

/-- First radius for both the pivot and the simultaneous batch. -/
def turn (m : ℕ) : ℝ := (1+3*(m:ℝ)*m)/(1+3*(m:ℝ))

theorem turnBounds (hm : 2 ≤ m) : (m:ℝ)-1 < turn m ∧ turn m < m := by
  have pos : 0 < 1+3*(m:ℝ) := by positivity
  have lim : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold turn
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> linarith only [lim]

theorem oneLt (hm : 2 ≤ m) : 1 < turn m := by
  have lim : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith only [lim,(turnBounds hm).1]

theorem identity (hm : 1 ≤ m) :
    power m 1 + box m = (power m 1 + W m)*turn m := by
  have p : (3:ℝ)^m = power m 1*3 := by
    unfold power
    rw [← pow_succ,show m-1+1 = m by omega]
  have pos : 0 < 1+3*(m:ℝ) := by positivity
  have e : turn m*(1+3*(m:ℝ)) = 1+3*(m:ℝ)*m :=
    div_mul_cancel₀ _ pos.ne'
  unfold W box
  rw [p]
  linarith only [congrArg (fun r : ℝ => power m 1*r) e]

theorem firstJump (hm : 2 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (mid 1) zero) 0 (turn m) := by
  have l : 1 ≤ m := by omega
  have w0 : 0 ≤ W m := by unfold W; positivity
  have bound := identity l
  have hz : s m zero < s m last := by norm_num [s]
  have hi := inMid.mpr (show 1 ≤ 1 ∧ 1 ≤ m from ⟨le_rfl,l⟩)
  have pass : ∀ u, s m zero < s m u → u = last := by
    intro u h
    cases u with
    | mid i => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) i]
    | other => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) m]
    | zero => exact (lt_irrefl _ h).elim
    | last => rfl
  have eq : lower (a m) (b m) (s m) (mid 1) zero last =
      rate (s m) (w m) (mid 1) zero last*turn m := by
    simp only [lower,rate,a,b,w,s,Nat.cast_one]
    linarith only [bound]
  refine ⟨zero_lt_one.trans (oneLt hm),?_,_,_,⟨last,inLast m,Or.inr ⟨hz,rfl,rfl⟩⟩,?_,eq⟩
  · rintro _ _ ⟨u,hu,(⟨lt,rfl,rfl⟩|⟨lt,rfl,rfl⟩)⟩
    · have ok := allUpper lt (middle le_rfl l).2
      have nonneg := positiveRates (L := -box m) (U := box m)
        (fun v (_ : v ∈ A m) => weights m v)
        (cutLine (a := a m) (b := b m) hi (inZero m) (middle le_rfl l).2
          ⟨u,hu,Or.inl ⟨lt,rfl,rfl⟩⟩)
      exact ok.trans (mul_le_mul_of_nonneg_left (by simpa using (oneLt hm).le) nonneg)
    obtain rfl := pass u lt
    exact eq.le
  simp only [rate,s,w,Nat.cast_one]
  linarith only [w0,powPos m 1]

theorem secondChoice (hm : 2 ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m)
      (turn m) ((m:ℝ)-turn m) (mid m) zero := by
  obtain ⟨low,high⟩ := turnBounds hm
  have one : 1 ≤ m := by omega
  have pos := sub_pos.mpr high
  have top : 1 ≤ box m := by simpa [power] using boxContains one m
  refine chosenAt one le_rfl (zero_lt_one.trans (oneLt hm)).le pos
    (by linarith only [low,top]) (by simp [power]) ?_
  intro i _ im
  rcases im.eq_or_lt with e|lt
  · subst i
    simp [power]
  have small : (i:ℝ)+1 ≤ m := by exact_mod_cast lt
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (show (i:ℝ)-turn m ≤ 0 by linarith only [small,low]) (powPos m i).le
  exact ⟨neg.trans pos.le,fun eq => ((neg.trans_lt pos).ne eq).elim⟩

theorem secondJump (hm : 2 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (mid m) zero) (turn m) m := by
  have one : 1 ≤ m := by omega
  obtain ⟨d,t,c,_,_,_,p,e⟩ := witness one le_rfl
  refine ⟨(turnBounds hm).2,?_,d,t,c,p,e⟩
  intro v u cut
  exact (weighted ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))).mp (fit m) v u
    (cutLine (inMid.mpr ⟨one,le_rfl⟩) (inZero m) (middle one le_rfl).2 cut)

theorem firstChoice (hm : 1 ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m) 0 (power m 1) (mid 1) zero := by
  simpa using chosen le_rfl hm

theorem separation (hm : 2 ≤ m) :
    path (A m) (a m) (b m) (s m) (w m) (-box m) 2 0 m ∧
    run (A m) (a m) (b m) (s m) (w m) m 0 m ∧
    ∀ y, restored (A m) (a m) (b m) (s m) (w m) (-box m) (box m) y ↔ (m:ℝ) ≤ y := by
  have one : 1 ≤ m := by omega
  exact ⟨⟨_,⟨_,_,_,(firstChoice one).1,firstJump hm⟩,
    _,⟨_,_,_,(secondChoice hm).1,secondJump hm⟩,rfl⟩,runToEnd m,terminal m⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
