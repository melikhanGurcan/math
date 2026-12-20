import IntervalCertificates.ClockSplit

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Merged
open Finset Stair
noncomputable section
open Row

variable {m j i : ℕ}

/- All adjustable rows share a slope. The two outer points are rigid. -/
def a (m : ℕ) : Row → ℝ
  | mid _ => -((m:ℝ)+1)*box m
  | _ => 0

def b (m : ℕ) : Row → ℝ
  | mid i => -(i:ℝ)*power m i
  | _ => 0

def s : Row → ℝ
  | mid _ => 1
  | other => 2
  | _ => 0

def w (m : ℕ) : Row → ℝ
  | mid i => power m i
  | _ => 0

theorem weights (m : ℕ) (u : Row) : 0 ≤ w m u := by
  cases u <;> simp [w,(powPos _ _).le]

theorem floorBound (hi : 1 ≤ i) (im : i ≤ m) :
    (i:ℝ)*power m i ≤ box m := by
  have im' : (i:ℝ) ≤ m := Nat.cast_le.mpr im
  have mm : (m:ℝ) ≤ (m:ℝ)*m :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hi.trans im)
  exact mul_le_mul (im'.trans mm) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m i))
    (powPos m i).le (by positivity)

theorem broad (m : ℕ) : -((m:ℝ)+1)*box m ≤ -box m := by
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sizeNonneg m)]

theorem start (m : ℕ) :
    ready (rows m) (a m) (b m) s (w m) (-box m) (box m) 0 := by
  refine ⟨zeroCertified _ _ _ _ _ _ _,edgePass ?_⟩
  intro u hu v hv
  have nn := sizeNonneg m
  have lim := (neg_nonpos.mpr nn).trans nn
  cases v with
  | last => simp at hv
  | zero | other =>
    refine ⟨0,neg_nonpos.mpr nn,nn,?_⟩
    cases u <;> simp [a,b]
    linarith only [broad m,nn]
  | mid k =>
    obtain ⟨hk,km⟩ := rowMid.mp hv
    have h := floorBound hk km
    cases u with
    | last => simp at hu
    | other =>
      refine ⟨-box m,le_rfl,lim,?_⟩
      simp only [a,b,s]
      linarith only [h]
    | zero | mid =>
      refine ⟨box m,lim,le_rfl,?_⟩
      simp only [a,b,s]
      linarith only [h,broad m]

theorem fit (m : ℕ) :
    restored (rows m) (a m) (b m) s (w m) (-box m) (box m) m := by
  refine ⟨Nat.cast_nonneg _,0,0,neg_nonpos.mpr (sizeNonneg m),sizeNonneg m,?_⟩
  intro u hu
  cases u with
  | mid i =>
    obtain ⟨_,im⟩ := rowMid.mp hu
    have t : (i:ℝ) ≤ m := Nat.cast_le.mpr im
    have pp := (powPos m i).le
    simp only [hit,a,b,w,mul_zero,add_zero]
    constructor <;> linarith only [broad m,sizeNonneg m,
      mul_nonneg pp (Nat.cast_nonneg (α := ℝ) m),mul_le_mul_of_nonneg_left t pp]
  | _ => simp [hit,a,b,w]

theorem chosen (hj : 1 ≤ j) (jm : j ≤ m) :
    selects (rows m) (a m) (b m) s (w m) (-box m) ((j:ℝ)-1) (power m j) zero (mid j) := by
  have pos := powPos m j
  have nn := (neg_nonpos.mpr (sizeNonneg m)).trans pos.le
  refine pin (rowZero m) (rowMid.mpr ⟨hj,jm⟩) nn ?_ ?_
  · simp only [tight,a,b,s,w]
    constructor <;> linarith
  intro u hu v hv uv
  have e : ∀ i, mid i ∈ rows m →
      (0:ℝ) ≤ -(i:ℝ)*power m i+power m i*((j:ℝ)-1)+power m j ∧
      ((0:ℝ) = -(i:ℝ)*power m i+power m i*((j:ℝ)-1)+power m j → i = j) := by
    intro i hi
    obtain ⟨bnd,unique⟩ := envelope (rowMid.mp hi).2 j
    exact ⟨by linarith only [bnd],fun eq => unique (by linarith only [eq])⟩
  have neg : ∀ i, -((m:ℝ)+1)*box m-power m i*((j:ℝ)-1) ≤ 0 := by
    intro i
    have nonneg : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hj)
    linarith only [broad m,sizeNonneg m,mul_nonneg (powPos m i).le nonneg]
  cases u <;> cases v <;> norm_num [s] at uv <;> simp at hu hv <;> simp [a,b,s,w]
  · exact ⟨pos.le,pos.ne'⟩
  · next i =>
      have h := e i (rowMid.mpr hv)
      simpa using h
  · next i =>
      constructor
      · linarith only [pos,neg i]
      intro eq
      linarith only [eq,pos,neg i]

theorem witness (hj : 1 ≤ j) (jm : j ≤ m) :
    ∃ d t, cuts (rows m) (a m) (b m) s (w m) zero (mid j) d t ∧
      family (rows m) (a m) (b m) s (w m) 1 d t ∧ 0 < t ∧ d = t*j := by
  refine ⟨lower (a m) (b m) s zero (mid j) other,rate s (w m) zero (mid j) other,
    ⟨other,rowOther _,Or.inr ⟨by norm_num [s],rfl,rfl⟩⟩,
    ⟨zero,rowZero _,mid j,rowMid.mpr ⟨hj,jm⟩,other,rowOther _,rfl,by norm_num [s],
      by norm_num [s],Or.inr rfl,rfl⟩,?_,?_⟩
  · simp [rate,s,w,powPos]
  simp only [lower,rate,a,b,s,w]
  linarith

theorem pairStep (hj : 1 ≤ j) (jm : j ≤ m) :
    batch (cuts (rows m) (a m) (b m) s (w m) zero (mid j)) ((j:ℝ)-1) j := by
  obtain ⟨d,t,c,_,pos,eq⟩ := witness hj jm
  refine ⟨by linarith,?_,d,t,c,pos,eq⟩
  rintro _ _ ⟨u,hu,(⟨lt,rfl,rfl⟩|⟨lt,rfl,rfl⟩)⟩
  · cases u <;> norm_num [s] at lt
  cases u <;> norm_num [s] at lt
  simp only [lower,rate,a,b,s,w]
  linarith

theorem groupStep (hm : 1 ≤ m) :
    batch (family (rows m) (a m) (b m) s (w m) 1) 0 m := by
  obtain ⟨d,t,_,g,pos,eq⟩ := witness hm le_rfl
  exact finishGroup ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m)) (fit m)
    (by exact_mod_cast hm) ⟨d,t,g,pos,eq⟩

theorem separation (hm : 1 ≤ m) :
    path (rows m) (a m) (b m) s (w m) (-box m) m 0 m ∧
    run (rows m) (a m) (b m) s (w m) 1 0 m ∧
    ∀ y, restored (rows m) (a m) (b m) s (w m) (-box m) (box m) y ↔ (m:ℝ) ≤ y := by
  have g := groupStep hm
  refine ⟨toPath _ _ _ _ _ _ (fun _ hj jm => ⟨_,_,_,(chosen hj jm).1,pairStep hj jm⟩),
    ⟨_,⟨_,g⟩,rfl⟩,?_⟩
  exact certifiedFit ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))
    (fun i _ => weights _ i) (batchCertified le_rfl (fun _ _ f => familyLine f) g) (fit m)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Merged
