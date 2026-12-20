import IntervalCertificates.ClockSplitMerged

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
open Finset Stair
noncomputable section
open Row

variable {m j i : ℕ}

/- Negate both clock lines of each staircase row, exchanging its two
   endpoints, and append a point of slope one and positive expansion rate. -/
def A (m : ℕ) := insert last (rows m)
def W (m : ℕ) : ℝ := (m:ℝ)*3^m

def a (m : ℕ) : Row → ℝ
  | mid i => (i:ℝ)*i*power m i
  | last => box m
  | _ => 0

def b (m : ℕ) : Row → ℝ
  | mid _ => ((m:ℝ)+1)*box m
  | last => box m
  | _ => 0

def s (m : ℕ) : Row → ℝ
  | mid i => -(i:ℝ)
  | other => -((m:ℝ)+1)
  | zero => 0
  | last => 1

def w (m : ℕ) : Row → ℝ
  | mid i => (i:ℝ)*power m i
  | last => W m
  | _ => 0

@[simp] theorem inZero (m : ℕ) : zero ∈ A m := by simp [A]
@[simp] theorem inOther (m : ℕ) : other ∈ A m := by simp [A]
@[simp] theorem inLast (m : ℕ) : last ∈ A m := by simp [A]
@[simp] theorem inMid : mid i ∈ A m ↔ 1 ≤ i ∧ i ≤ m := by simp [A]

theorem weights (m : ℕ) (u : Row) : 0 ≤ w m u := by
  cases u <;> simp only [w,W,power] <;> positivity

theorem capacity (m : ℕ) : W m*m = box m := by
  unfold W box
  linarith

theorem large (m : ℕ) : box m ≤ ((m:ℝ)+1)*box m := by
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sizeNonneg m)]

theorem roof (im : i ≤ m) : (i:ℝ)*i*power m i ≤ box m := by
  have e : (i:ℝ) ≤ m := Nat.cast_le.mpr im
  exact mul_le_mul (mul_le_mul e e (by positivity) (by positivity))
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m i)) (powPos m i).le (by positivity)

theorem maxLower {u} (hu : u ∈ A m) : a m u ≤ box m := by
  cases u with
  | mid i => exact roof (inMid.mp hu).2
  | _ => simp [a,sizeNonneg]

theorem minUpper (m : ℕ) (u : Row) : 0 ≤ b m u := by
  cases u <;> simp only [b] <;> linarith only [sizeNonneg m,large m]

theorem start (m : ℕ) :
    ready (A m) (a m) (b m) (s m) (w m) (-box m) (box m) 0 := by
  refine ⟨zeroCertified _ _ _ _ _ _ _,edgePass ?_⟩
  intro u hu v hv
  have nn := sizeNonneg m
  have lim := (neg_nonpos.mpr nn).trans nn
  have h := maxLower hu
  cases v with
  | mid | last =>
    refine ⟨0,neg_nonpos.mpr nn,nn,?_⟩
    simp only [b,mul_zero,add_zero]
    linarith only [h,large m]
  | other =>
    refine ⟨-box m,le_rfl,lim,?_⟩
    cases u with
    | mid i =>
      have e : (i:ℝ) ≤ m := Nat.cast_le.mpr (inMid.mp hu).2
      simp only [s,b]
      linarith only [h,mul_le_mul_of_nonneg_right e nn]
    | _ =>
      simp only [s,b,a]
      linarith only [nn,large m]
  | zero =>
    cases u with
    | mid i =>
      have e : 1 ≤ (i:ℝ) := by exact_mod_cast (inMid.mp hu).1
      refine ⟨box m,lim,le_rfl,?_⟩
      simp only [s,b]
      linarith only [h,le_mul_of_one_le_left nn e]
    | last =>
      refine ⟨-box m,le_rfl,lim,?_⟩
      simp [a,b,s]
    | _ => exact ⟨0,neg_nonpos.mpr nn,nn,by simp [a,b]⟩

theorem fit (m : ℕ) :
    restored (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m := by
  refine ⟨Nat.cast_nonneg _,0,0,neg_nonpos.mpr (sizeNonneg m),sizeNonneg m,?_⟩
  intro u hu
  simp only [hit,mul_zero,add_zero]
  refine ⟨?_,add_nonneg (minUpper m u) (mul_nonneg (weights m u) (Nat.cast_nonneg _))⟩
  cases u with
  | mid i =>
    have e : (i:ℝ) ≤ m := Nat.cast_le.mpr (inMid.mp hu).2
    simp only [a,w]
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg
      (Nat.cast_nonneg (α := ℝ) i) (powPos m i).le)]
  | _ => simp [a,w,capacity]

theorem middle (hj : 1 ≤ j) (jm : j ≤ m) :
    s m other < s m (mid j) ∧ s m (mid j) < s m zero := by
  have lo : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hi : (j:ℝ) ≤ m := Nat.cast_le.mpr jm
  simp only [s]
  constructor <;> linarith

theorem extremes {u} (hu : u ∈ A m) :
    s m other ≤ s m u ∧ s m u ≤ s m last := by
  cases u with
  | mid i =>
    obtain ⟨hi,im⟩ := inMid.mp hu
    obtain ⟨l,r⟩ := middle hi im
    exact ⟨l.le,r.le.trans (by norm_num [s])⟩
  | _ =>
    simp only [s]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) m]

/-- A positive lower bound pins a unique pivot whenever its indexed
    term alone attains the envelope. -/
theorem chosenAt {x r : ℝ} (hj : 1 ≤ j) (jm : j ≤ m)
    (hr : 0 ≤ r) (xp : 0 < x) (xu : x ≤ box m)
    (meet : ((j:ℝ)-r)*power m j = x)
    (env : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      ((i:ℝ)-r)*power m i ≤ x ∧ (((i:ℝ)-r)*power m i = x → i = j)) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m) r x (mid j) zero := by
  refine pin (inMid.mpr ⟨hj,jm⟩) (inZero m) ((neg_nonpos.mpr (sizeNonneg m)).trans xp.le)
    ⟨(middle hj jm).2,?_⟩ ?_
  · simp only [s,a,b,w]
    linarith only [congrArg (fun v : ℝ => (j:ℝ)*v) meet]
  intro u hu v hv uv
  by_cases yz : u = zero
  · subst u
    have top : v = last := by
      cases v with
      | last => rfl
      | mid i => simp only [s] at uv; linarith only [uv,Nat.cast_nonneg (α := ℝ) i]
      | _ =>
        simp only [s] at uv
        linarith only [uv,Nat.cast_nonneg (α := ℝ) m]
    subst v
    have n := mul_nonneg (weights m last) hr
    simp only [a,b,w,s] at n ⊢
    constructor
    · linarith only [n,xp,xu]
    intro eq
    linarith only [n,xp,xu,eq]
  have lo : a m u-w m u*r+s m u*x ≤ 0 ∧
      (a m u-w m u*r+s m u*x = 0 → u = mid j) := by
    cases u with
    | mid i =>
      obtain ⟨hi,im⟩ := inMid.mp hu
      obtain ⟨le,eq⟩ := env i hi im
      have ip : 0 < (i:ℝ) := by exact_mod_cast hi
      simp only [a,w,s,Row.mid.injEq]
      refine ⟨by linarith only [mul_le_mul_of_nonneg_left le ip.le],fun e => eq ?_⟩
      apply mul_left_cancel₀ ip.ne'
      linarith only [e]
    | other =>
      simp only [a,w,s]
      have p := mul_pos (show 0 < (m:ℝ)+1 by positivity) xp
      constructor
      · linarith only [p]
      intro eq
      linarith only [p,eq]
    | last => exact (uv.not_ge (extremes hv).2).elim
    | zero => exact (yz rfl).elim
  have up : 0 ≤ b m v+w m v*r+s m v*x ∧
      (0 = b m v+w m v*r+s m v*x → v = zero) := by
    have n := mul_nonneg (weights m v) hr
    cases v with
    | other => exact (uv.not_ge (extremes hu).1).elim
    | mid i =>
      have e : (i:ℝ) ≤ m := Nat.cast_le.mpr (inMid.mp hv).2
      have l := mul_le_mul e xu xp.le (Nat.cast_nonneg (α := ℝ) _)
      simp only [b,s]
      constructor
      · linarith only [l,n,xu,xp]
      intro eq
      linarith only [l,n,xu,xp,eq]
    | last =>
      simp only [b,s]
      constructor
      · linarith only [n,xp,xu]
      intro eq
      linarith only [n,xp,xu,eq]
    | zero => simp [b,w,s]
  exact ⟨lo.1.trans up.1,fun eq =>
    ⟨lo.2 (by linarith only [lo.1,up.1,eq]),up.2 (by linarith only [lo.1,up.1,eq])⟩⟩


end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Mirror
