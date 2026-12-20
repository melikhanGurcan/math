import IntervalCertificates.ClockSplitMirror

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
open Finset Stair
noncomputable section
open Row

variable {m j i : ℕ}

theorem chosen (hj : 1 ≤ j) (jm : j ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m)
      ((j:ℝ)-1) (power m j) (mid j) zero := by
  have hr : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hj)
  refine chosenAt hj jm hr (powPos m j) (boxContains (hj.trans jm) j) ?_ ?_
  · simp
  intro i _ im
  rw [show (i:ℝ)-(j-1:ℝ) = (i:ℝ)-j+1 by linarith]
  exact envelope im j

/-- The fixed row on the far left certifies failure and demands radius j. -/
theorem witness (hj : 1 ≤ j) (jm : j ≤ m) :
    ∃ d t, cuts (A m) (a m) (b m) (s m) (w m) (mid j) zero d t ∧
      family (A m) (a m) (b m) (s m) (w m) (s m (mid j)) d t ∧
      d = upper (a m) (b m) (s m) other (mid j) zero ∧
      t = rate (s m) (w m) other (mid j) zero ∧ 0 < t ∧ d = t*j := by
  obtain ⟨l,r⟩ := middle hj jm
  refine ⟨_,_,⟨other,inOther m,Or.inl ⟨l,rfl,rfl⟩⟩,
    ⟨other,inOther m,mid j,inMid.mpr ⟨hj,jm⟩,zero,inZero m,rfl,l,r,Or.inl rfl,rfl⟩,
    rfl,rfl,?_,?_⟩
  · have p := sub_pos.mpr (l.trans r)
    have q : 0 < w m (mid j) := mul_pos (by exact_mod_cast hj) (powPos m j)
    unfold rate
    linarith only [mul_pos p q,show w m other = 0 by rfl,show w m zero = 0 by rfl,
      mul_nonneg (sub_nonneg.mpr l.le) (weights m zero),
      mul_nonneg (sub_nonneg.mpr r.le) (weights m other)]
  simp only [upper,rate,a,b,s,w]
  linarith

theorem firstFailure (hj : 1 ≤ j) (jm : j ≤ m) :
    upper (a m) (b m) (s m) other (mid j) zero >
      rate (s m) (w m) other (mid j) zero*((j:ℝ)-1) := by
  obtain ⟨d,t,_,_,hd,ht,p,e⟩ := witness hj jm
  rw [← hd,← ht]
  linarith only [p,e]

theorem allUpper {u v} (l : s m u < s m (mid j)) (r : s m (mid j) < s m v) :
    upper (a m) (b m) (s m) u (mid j) v ≤ rate (s m) (w m) u (mid j) v*j := by
  have mid0 : a m (mid j) = w m (mid j)*j := by simp only [a,w]; linarith
  have nonneg := Nat.cast_nonneg (α := ℝ) j
  have L := sub_nonneg.mpr r.le
  have R := sub_nonneg.mpr l.le
  unfold upper rate
  rw [mid0]
  linarith only [mul_nonneg L (minUpper m u),mul_nonneg R (minUpper m v),
    mul_nonneg (mul_nonneg L (weights m u)) nonneg,
    mul_nonneg (mul_nonneg R (weights m v)) nonneg]

theorem allLower {u v} (hu : u ∈ A m) (hv : v ∈ A m)
    (l : s m u < s m (mid j)) (r : s m (mid j) < s m v) :
    lower (a m) (b m) (s m) u (mid j) v ≤ rate (s m) (w m) u (mid j) v*j := by
  have L := sub_nonneg.mpr r.le
  have R := sub_nonneg.mpr l.le
  have top : box m ≤ b m (mid j) := large m
  have nn : 0 ≤ rate (s m) (w m) u (mid j) v :=
    add_nonneg (add_nonneg (mul_nonneg L (weights m u))
      (mul_nonneg (sub_nonneg.mpr (l.trans r).le) (weights m (mid j))))
      (mul_nonneg R (weights m v))
  refine le_trans ?_ (mul_nonneg nn (Nat.cast_nonneg _))
  unfold lower
  linarith only [mul_le_mul_of_nonneg_left ((maxLower hu).trans top) L,
    mul_le_mul_of_nonneg_left ((maxLower hv).trans top) R]

theorem onlyMiddle (hj : 1 ≤ j) (jm : j ≤ m) {u} (eq : s m u = s m (mid j)) :
    u = mid j := by
  obtain ⟨lo,hi⟩ := middle hj jm
  cases u with
  | mid i => simpa [s] using eq
  | other => exact (lo.ne eq).elim
  | zero => exact (hi.ne eq.symm).elim
  | last => exact ((hi.trans (show s m zero < s m last by norm_num [s])).ne eq.symm).elim

theorem groupStep (hj : 1 ≤ j) (jm : j ≤ m) :
    batch (family (A m) (a m) (b m) (s m) (w m) (s m (mid j))) ((j:ℝ)-1) j := by
  obtain ⟨d,t,_,f,_,_,p,e⟩ := witness hj jm
  refine ⟨by linarith,?_,d,t,f,p,e⟩
  rintro _ _ ⟨u,hu,y,_,v,hv,eq,l,r,hd,rfl⟩
  obtain rfl := onlyMiddle hj jm eq
  rcases hd with rfl | rfl
  · exact allUpper l r
  exact allLower hu hv l r

theorem runToEnd (m : ℕ) :
    run (A m) (a m) (b m) (s m) (w m) m 0 m :=
  toRun _ _ _ _ _ (fun _ hj jm => ⟨_,groupStep hj jm⟩)

theorem terminal (m : ℕ) :
    ∀ y, restored (A m) (a m) (b m) (s m) (w m) (-box m) (box m) y ↔ (m:ℝ) ≤ y := by
  have nonneg := fun u (_ : u ∈ A m) => weights m u
  have atEnd := (accounting nonneg (start m) (runToEnd m)).1
  exact certifiedFit ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))
    nonneg atEnd.1 (fit m)


end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
