import IntervalCertificates.ClockCentreStair

/- All strictly positive numbers of middle-slope batches occur.
   The active pivot (0,j) supplies a failed cut with third row m+1.
   Resolving the whole middle slope increases the radius by exactly one. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Stair

open Finset
noncomputable section

variable {m i j k : ℕ}

theorem fromStart (m : ℕ) :
    ready (labels m) (left m) (right m) slope (weight m) (-(box m)) (box m) 0 :=
  ⟨zeroCertified _ _ _ _ _ _ _,endsPass m⟩

theorem upperAt (ij : slope i < slope j) (jk : slope j < slope k)
    (jm : j ≤ m) :
    upper (left m) (right m) slope i j k ≤ rate slope (weight m) i j k * j := by
  have jpos : 0 < j := Nat.zero_lt_of_lt (Nat.cast_lt.mp ij)
  have h : left m j ≤ -box m := by
    unfold left
    rw [if_pos ⟨jpos,jm⟩]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sizeNonneg m)]
  have u := mul_le_mul_of_nonneg_left (h.trans (rightFloor m i)) (sub_nonneg.mpr jk.le)
  have v := mul_le_mul_of_nonneg_left (h.trans (rightFloor m k)) (sub_nonneg.mpr ij.le)
  have nn : 0 ≤ rate slope (weight m) i j k :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr jk.le) (weightNonneg m i))
        (mul_nonneg (sub_nonneg.mpr (ij.trans jk).le) (weightNonneg m j)))
      (mul_nonneg (sub_nonneg.mpr ij.le) (weightNonneg m k))
  unfold upper
  exact le_trans (by linarith only [u,v]) (mul_nonneg nn (Nat.cast_nonneg j))

theorem lowerAt (m : ℕ) (ij : slope i < slope j) (jk : slope j < slope k) :
    lower (left m) (right m) slope i j k ≤ rate slope (weight m) i j k * j := by
  have p := sub_nonneg.mpr jk.le
  have q := sub_nonneg.mpr ij.le
  have t := Nat.cast_nonneg (α := ℝ) j
  unfold lower right rate
  linarith only [mul_nonpos_of_nonneg_of_nonpos p (leftRoof m i),
    mul_nonpos_of_nonneg_of_nonpos q (leftRoof m k),
    mul_nonneg (mul_nonneg p (weightNonneg m i)) t,
    mul_nonneg (mul_nonneg q (weightNonneg m k)) t]

theorem clearsAll (jm : j ≤ m) :
    satisfies (family (labels m) (left m) (right m) slope (weight m) (slope j)) j := by
  rintro _ _ ⟨u,_,v,_,z,_,e,uv,vz,hd,rfl⟩
  have eq : v = j := Nat.cast_injective (R := ℝ) e
  subst v
  rcases hd with rfl|rfl
  · exact upperAt uv vz jm
  exact lowerAt m uv vz

theorem lastCut (jm : j ≤ m) (hj : 0 < j) :
    ∃ d t, cuts (labels m) (left m) (right m) slope (weight m) 0 j d t ∧
      family (labels m) (left m) (right m) slope (weight m) (slope j) d t ∧
      0 < t ∧ d = t*j := by
  have u : 0 ∈ labels m := mem_range.mpr (by omega)
  have v : j ∈ labels m := mem_range.mpr (by omega)
  have z : m+1 ∈ labels m := mem_range.mpr (by omega)
  have ij : slope 0 < slope j := Nat.cast_lt.mpr hj
  have jk : slope j < slope (m+1) := Nat.cast_lt.mpr (by omega)
  refine ⟨lower (left m) (right m) slope 0 j (m+1),rate slope (weight m) 0 j (m+1),
    ⟨m+1,z,Or.inr ⟨jk,rfl,rfl⟩⟩,⟨0,u,j,v,m+1,z,rfl,ij,jk,Or.inr rfl,rfl⟩,?_,?_⟩
  · have wj : 0 < weight m j := by
      unfold weight power
      rw [if_pos ⟨hj,jm⟩]
      positivity
    have a := mul_nonneg (sub_nonneg.mpr jk.le) (weightNonneg m 0)
    have b := mul_pos (sub_pos.mpr (ij.trans jk)) wj
    have c := mul_nonneg (sub_nonneg.mpr ij.le) (weightNonneg m (m+1))
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos a b) c
  unfold lower rate right
  obtain ⟨a,_,b,c,_,d⟩ := outer m
  rw [a,b,c,d]
  linarith only [ij]

/-- Both the pivot and the exact radius jump are witnessed. -/
theorem unitBatch (jm : j ≤ m) (hj : 0 < j) :
    activePair (labels m) (left m) (right m) slope (weight m)
      (-(box m)) ((j:ℝ)-1) (power m j) 0 j ∧
    ¬ satisfies (cuts (labels m) (left m) (right m) slope (weight m) 0 j) ((j:ℝ)-1) ∧
    batch (family (labels m) (left m) (right m) slope (weight m) (slope j)) ((j:ℝ)-1) j := by
  obtain ⟨d,t,cut,family',pos,eq⟩ := lastCut jm hj
  refine ⟨chosen jm hj,?_,by linarith,clearsAll jm,d,t,family',pos,eq⟩
  intro ok
  linarith only [ok d t cut,pos,eq]

theorem sequence (a n : ℕ) (sum : a+n = m) :
    run (labels m) (left m) (right m) slope (weight m) n a m := by
  induction n generalizing a with
  | zero =>
    change (a:ℝ) = m
    have eq : a = m := by omega
    rw [eq]
  | succ n ih =>
    change ∃ y, step (labels m) (left m) (right m) slope (weight m) a y ∧
      run (labels m) (left m) (right m) slope (weight m) n y m
    have g := (unitBatch (j := a+1) (m := m) (by omega) (by omega)).2.2
    rw [show (↑(a+1:ℕ):ℝ)-1 = a by simp] at g
    exact ⟨↑(a+1:ℕ),⟨_,g⟩,ih _ (by omega)⟩

theorem sharp (m : ℕ) :
    run (labels m) (left m) (right m) slope (weight m)
      (((labels m).image slope).card-2) 0 m ∧
    ∀ y, restored (labels m) (left m) (right m) slope (weight m) (-(box m)) (box m) y ↔
      (m:ℝ) ≤ y := by
  have path : run (labels m) (left m) (right m) slope (weight m) m 0 m := by
    simpa only [Nat.cast_zero] using sequence (m := m) 0 m (Nat.zero_add m)
  have lu := (neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m)
  have hw : ∀ i ∈ labels m, 0 ≤ weight m i := fun i _ => weightNonneg m i
  have endReady := (accounting hw (fromStart m) path).1
  have fit : restored (labels m) (left m) (right m) slope (weight m) (-(box m)) (box m) m := by
    by_contra bad
    have h := (linearBound lu hw (fromStart m) path).2 bad
    rw [distinct] at h
    omega
  refine ⟨?_,certifiedFit lu hw endReady.1 fit⟩
  rw [distinct,Nat.add_sub_cancel]
  exact path

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Stair
