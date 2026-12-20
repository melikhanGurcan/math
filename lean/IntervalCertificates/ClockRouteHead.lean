import IntervalCertificates.ClockRouteStair

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node
variable {m i : ℕ}

theorem firstChoice (hm : 6 ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m) 0 (power m 1) lead east := by
  simpa only [Nat.cast_one,sub_self] using chosen hm (j := 1) le_rfl (by omega)

theorem firstPick (m : ℕ) :
    pick (A m) (a m) (b m) (s m) (w m) 0 lead east = s m lead :=
  picked (origIn m) (by norm_num [s]) (by norm_num [s]) (by simp [point])
    (by simp [point]) (powPos m 1) (by norm_num [due])

theorem firstPair (hm : 6 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) lead east) 0 1 := by
  refine leftBatch hm (origIn m) (p := lead) (q := east)
    (by norm_num [s]) (by norm_num [s]) (by simp [point])
    (by simp [point]) (powPos m 1) (by norm_num [due]) (by norm_num [due]) ?_
  intro k _ h
  have e := sizeNonneg m
  cases k <;> simp only [s] at h <;> linarith

theorem firstGroup (hm : 6 ≤ m) :
    batch (family (A m) (a m) (b m) (s m) (w m) (s m lead)) 0 2 := by
  refine groupBatch (origIn m) (mateIn m) (eastIn m)
    (by norm_num [s]) (by norm_num [s]) (by simp [point])
    (by simp [point]) (by norm_num [w]) rfl rfl (by norm_num)
    (groupBound hm (by norm_num) ?_)
  intro u _ eq
  have e := sizeNonneg m
  cases u with
  | lead | mate => norm_num [due,b]
  | stair i => simp only [s] at eq; linarith only [eq,Nat.cast_nonneg (α := ℝ) i]
  | _ => simp only [s] at eq; linarith

theorem firstBoth (hm : 6 ≤ m) :
    forcedMove .both (A m) (a m) (b m) (s m) (w m) (-box m) 0 2 := by
  refine force (firstChoice hm) (firstPick m) (combineRight ?_ (firstGroup hm))
  exact persist (L := -box m) (U := box m) (fun u _ => weights hm u) (fun _ _ f => cutLine (firstIn m) (eastIn m) (by norm_num [s]) f)
      (firstPair hm).2.1 (by norm_num)

theorem weightCap (hm : 6 ≤ m) {u} (hu : u ∈ A m) : w m u ≤ w m vault := by
  have big := large hm
  have e : power m 1 = 3 * power m 2 := by
    unfold power
    rw [show m-1 = m-2+1 by omega,pow_succ,mul_comm]
  have v : 3 * power m 2 ≤ w m vault := mul_le_mul_of_nonneg_right
    (show (3:ℝ) ≤ m-3 by linarith) (powPos m 2).le
  have p : 1 ≤ power m 2 := one_le_pow₀ (by norm_num)
  cases u with
  | stair i =>
    obtain ⟨lo,hi⟩ := stairIn.mp hu
    have a := (envelope hi 2).1
    have i3 : (3:ℝ) ≤ i := by exact_mod_cast lo
    norm_num at a
    simp only [w]
    simp only [w] at v
    linarith only [a,mul_nonneg (sub_nonneg.mpr i3) (powPos m i).le,v,powPos m i,p]
  | vault => exact le_rfl
  | spur =>
    have le : power m 3 ≤ power m 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact le.trans (le_trans (by linarith) v)
  | _ =>
    refine le_trans ?_ v
    simp only [w]
    linarith

theorem secondPair (hm : 6 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) rear west) 1 ((m:ℝ)-1) := by
  have hi := tall hm
  have big := large hm
  have d : s m west < s m vault := by simp only [s]; linarith
  refine ⟨by linarith,?_,_,_,⟨vault,bridgeIn m,Or.inr ⟨d,rfl,rfl⟩⟩,?_,?_⟩
  · rintro _ _ ⟨k,hk,(⟨g,rfl,rfl⟩|⟨g,rfl,rfl⟩)⟩
    · cases k with
      | stair i =>
        have q := Nat.cast_le (α := ℝ) |>.mpr (stairIn.mp hk).2
        simp only [s] at g; linarith
      | _ => simp only [s] at g; linarith
    have e : s m west + 1 ≤ s m k := by
      cases k with
      | stair i =>
        have q := Nat.cast_le (α := ℝ) |>.mpr (stairIn.mp hk).2
        simp only [s]; linarith
      | _ => simp only [s] at g ⊢; linarith
    have t : due m k ≤ (m:ℝ) := by
      cases k with
      | stair i => exact Nat.cast_le.mpr (stairIn.mp hk).2
      | _ => simp only [due];linarith
    have ub := mul_le_mul_of_nonneg_left t (weights hm k)
    have bound := weightCap hm hk
    have g1 := mul_le_mul_of_nonneg_right e (weights hm vault)
    change -box m - 2 + 1 ≤ s m k at e
    change w m k ≤ ((m:ℝ)-3)*power m 2 at bound
    change (-box m - 2 + 1)*(((m:ℝ)-3)*power m 2) ≤ s m k*(((m:ℝ)-3)*power m 2) at g1
    unfold lower rate a
    simp only [s,w,b,due] at ub g1 bound ⊢
    linarith only [ub,bound,g1]
  · have w2 := powPos m 2
    have wb := weights hm vault
    simp only [s,w,rate] at *
    linarith only [w2,wb]
  simp only [s,w,a,b,rate,lower,due]
  linarith

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
