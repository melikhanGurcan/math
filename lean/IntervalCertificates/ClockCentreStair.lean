import IntervalCertificates.ClockCentreRun

/- The staircase of Section 8, on indices 0 through m+1.
   The two outer rows are point intervals of weight zero. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Stair

open Finset
noncomputable section

def labels (m : ℕ) := range (m+2)
def slope (i : ℕ) : ℝ := i
def power (m i : ℕ) : ℝ := 3^(m-i)
def box (m : ℕ) : ℝ := (m:ℝ)*m*3^m
def weight (m i : ℕ) : ℝ := if 0 < i ∧ i ≤ m then (i:ℝ)*power m i else 0
def left (m i : ℕ) : ℝ := if 0 < i ∧ i ≤ m then -((m:ℝ)+1)*box m else 0
def right (m i : ℕ) : ℝ := -(i:ℝ)*weight m i

variable {m i j : ℕ}

theorem distinct (m : ℕ) : ((labels m).image slope).card = m+2 := by
  rw [card_image_of_injective _ (show Function.Injective slope from Nat.cast_injective)]
  exact card_range _

theorem outer (m : ℕ) :
    left m 0 = 0 ∧ right m 0 = 0 ∧ weight m 0 = 0 ∧
    left m (m+1) = 0 ∧ right m (m+1) = 0 ∧ weight m (m+1) = 0 := by
  simp [left,right,weight]

theorem sizeNonneg (m : ℕ) : 0 ≤ box m := by
  unfold box
  positivity

theorem weightNonneg (m i : ℕ) : 0 ≤ weight m i := by
  unfold weight power
  split <;> positivity

theorem boxContains (hm : 1 ≤ m) (j : ℕ) : power m j ≤ box m := by
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have big : 1 ≤ (m:ℝ)*m := one.trans (le_mul_of_one_le_right (by positivity) one)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.sub_le m j)).trans
    (le_mul_of_one_le_left (by positivity) big)

theorem rightFloor (m i : ℕ) : -box m ≤ right m i := by
  unfold right weight
  split
  · next h =>
      have im : (i:ℝ) ≤ m := Nat.cast_le.mpr h.2
      have le : (i:ℝ)*i*power m i ≤ box m := by
        apply mul_le_mul (mul_le_mul im im (by positivity) (by positivity)) _
          (by unfold power; positivity) (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le m i)
      linarith only [le]
  simpa using sizeNonneg m

theorem leftRoof (m i : ℕ) : left m i ≤ 0 := by
  unfold left
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sizeNonneg _)
  exact le_rfl

theorem firstHalf (hi : i ≤ m) {x r : ℝ} (hx : 0 ≤ x) (xu : x ≤ box m) (hr : 0 ≤ r) :
    left m i-weight m i*r+slope i*x ≤ 0 := by
  by_cases z : i = 0
  · subst i
    simp [left,weight,slope]
  have pos : 0 < i := Nat.pos_of_ne_zero z
  have le : (i:ℝ)*x ≤ (m:ℝ)*box m :=
    mul_le_mul (Nat.cast_le.mpr hi) xu hx (by positivity)
  unfold left slope
  rw [if_pos ⟨pos,hi⟩]
  linarith only [le,sizeNonneg m,mul_nonneg (weightNonneg m i) hr]

theorem endsPass (m : ℕ) :
    satisfies (endpoints (labels m) (left m) (right m) slope (weight m) (-(box m)) (box m)) 0 := by
  rintro _ _ ⟨i,hi,j,hj,rfl,rfl⟩
  have im := mem_range.mp hi
  have jm := mem_range.mp hj
  have nn := sizeNonneg m
  unfold gap edge slope
  rw [mul_zero]
  split
  · next less =>
      have lt := Nat.cast_lt.mp less
      have p := firstHalf (i := i) (m := m) (by omega) nn le_rfl (le_refl 0)
      have one : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      unfold slope at p
      linarith only [p,rightFloor m j,le_mul_of_one_le_left nn one]
  next ge =>
    have le := Nat.cast_le.mp (le_of_not_gt ge)
    by_cases eq : i = j
    · subst i
      by_cases h : 0 < j ∧ j ≤ m
      · have e : left m j = -((m:ℝ)+1)*box m := if_pos h
        linarith only [e,rightFloor m j,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) nn]
      simp [left,right,weight,h]
    have jlim : (j:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    have h1 : left m i-(i:ℝ)*box m ≤ -((m:ℝ)+1)*box m := by
      by_cases last : i = m+1
      · subst i
        rw [(outer m).2.2.2.1,Nat.cast_add,Nat.cast_one]
        linarith
      have e : left m i = -((m:ℝ)+1)*box m := if_pos ⟨by omega,by omega⟩
      linarith only [e,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) nn]
    linarith only [h1,rightFloor m j,mul_le_mul_of_nonneg_right jlim nn]

theorem powerGap (d : ℕ) : (d:ℝ)+1 ≤ 3^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α := ℝ) d]

/-- Every upper line lies above zero at the selected clock. -/
theorem secondHalf (i : ℕ) :
    0 ≤ right m i+weight m i*((j:ℝ)-1)+slope i*power m j := by
  have pos : 0 ≤ power m j := by unfold power; positivity
  unfold right weight slope
  split
  · next h =>
      have gap : ((i:ℝ)-(j:ℝ)+1)*power m i ≤ power m j := by
        rcases lt_or_ge i j with lt | ge
        · have a : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
          exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [a])
            (by unfold power; positivity)).trans pos
        have g := powerGap (i-j)
        rw [Nat.cast_sub ge] at g
        have e : power m j = 3^(i-j)*power m i := by
          unfold power
          rw [← pow_add,show i-j+(m-i) = m-j by omega]
        rw [e]
        exact mul_le_mul_of_nonneg_right g (by unfold power; positivity)
      linarith only [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) i)]
  simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pos

theorem chosen (jm : j ≤ m) (hj : 0 < j) :
    activePair (labels m) (left m) (right m) slope (weight m)
      (-(box m)) ((j:ℝ)-1) (power m j) 0 j := by
  have nn := sizeNonneg m
  have pos : 0 ≤ power m j := by unfold power; positivity
  have meet : tight (fun i => left m i-weight m i*((j:ℝ)-1))
      (fun i => right m i+weight m i*((j:ℝ)-1)) slope 0 j (power m j) := by
    constructor
    · exact Nat.cast_lt.mpr hj
    simp only [left,right,slope,weight,Nat.cast_zero,if_pos (show 0 < j ∧ j ≤ m from ⟨hj,jm⟩),
      if_neg (show ¬ (0 < 0 ∧ 0 ≤ m) by omega)]
    linarith only [nn]
  have a0 : 0 ∈ labels m := mem_range.mpr (by omega)
  have aj : j ∈ labels m := mem_range.mpr (by omega)
  refine ⟨a0,aj,⟨(neg_nonpos.mpr nn).trans pos,?_,Or.inr ⟨0,a0,j,aj,meet⟩⟩,meet⟩
  intro p _ q hq pq
  have qm := mem_range.mp hq
  have lt := Nat.cast_lt.mp pq
  exact (firstHalf (i := p) (m := m) (by omega) pos (boxContains (by omega) j)
    (sub_nonneg.mpr (by exact_mod_cast hj))).trans (secondHalf q)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Stair
