import IntervalCertificates.ClockRouteChoose

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node
variable {m j : ℕ} {r : ℝ}

theorem slopes (hm : 6 ≤ m) (hj : 3 ≤ j) (jm : j ≤ m) :
    s m west < s m (stair j) ∧ s m (stair j) < s m origin := by
  have hi := Nat.cast_le (α := ℝ) |>.mpr jm
  have lo : (3:ℝ) ≤ j := by exact_mod_cast hj
  simp only [s]
  constructor <;> linarith only [lo,hi,tall hm]

theorem speed (m : ℕ) (hj : 3 ≤ j) : 0 < w m (stair j) := by
  exact mul_pos (by exact_mod_cast (show 0 < j by omega)) (powPos m j)

theorem indexPick (hm : 6 ≤ m) (hj : 3 ≤ j) (jm : j ≤ m) (lt : r < j) :
    pick (A m) (a m) (b m) (s m) (w m) r (stair j) origin = s m (stair j) :=
  picked (westIn m) (slopes hm hj jm).1 (slopes hm hj jm).2 (by simp [point])
    (by simp [point]) (speed m hj) lt

theorem indexGroup (hm : 6 ≤ m) (hj : 3 ≤ j) (jm : j ≤ m) (ne : j ≠ 4)
    (lt : r < j) :
    batch (family (A m) (a m) (b m) (s m) (w m) (s m (stair j))) r j := by
  refine groupBatch (westIn m) (stairIn.mpr ⟨hj,jm⟩) (origIn m)
    (slopes hm hj jm).1 (slopes hm hj jm).2 (by simp [point])
    (by simp [point]) (speed m hj) rfl rfl lt (groupBound hm (Nat.cast_nonneg _) ?_)
  intro u _ eq
  have hi := Nat.cast_le (α := ℝ) |>.mpr jm
  have lo : (3:ℝ) ≤ j := by exact_mod_cast hj
  have big := tall hm
  cases u with
  | stair i =>
    have f : i = j := by simpa [s] using eq
    subst i
    exact ⟨le_rfl,rfl⟩
  | twin =>
    have f : (j:ℝ) = 4 := by simp only [s] at eq; linarith
    exact (ne (by exact_mod_cast f)).elim
  | _ => simp only [s] at eq; linarith

theorem twinGroup (hm : 6 ≤ m) :
    batch (family (A m) (a m) (b m) (s m) (w m) (s m (stair 4))) 3 m := by
  have big := tall hm
  have six := large hm
  refine groupBatch (westIn m) (twinIn m) (origIn m)
    (by simp only [s];linarith) (by norm_num [s]) (by simp [point])
    (by simp [point]) (by norm_num [w]) (by norm_num [s]) rfl (by linarith) ?_
  exact fun d t c => (weighted ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))).mp
    (fit hm) d t (familyLine c)

theorem latePair (hm : 6 ≤ m) (hj : 5 ≤ j) (jm : j ≤ m) (lt : r < j) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (stair j) origin) r j := by
  have q : 3 ≤ j := by omega
  refine leftBatch hm (westIn m) (slopes hm q jm).1 (slopes hm q jm).2
    (by simp [point]) (by simp [point]) (speed m q) (Nat.cast_nonneg _) lt ?_
  intro k _ h
  have lo : (5:ℝ) ≤ j := by exact_mod_cast hj
  have b0 := sizeNonneg m
  cases k with
  | stair i => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) i]
  | _ => simp only [s] at h; simp only [due]; linarith

theorem thirdPair (hm : 6 ≤ m) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) (stair 3) origin) 2 4 := by
  have g := powPos m 3
  have l := (slopes hm (le_refl 3) (by omega)).2
  refine ⟨by norm_num,?_,_,_,⟨spur,spurIn m,Or.inr ⟨by norm_num [s],rfl,rfl⟩⟩,?_,?_⟩
  · rintro _ _ ⟨k,_,(⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩)⟩
    · exact upperTest hm h l (by norm_num [due]) (by norm_num)
    have hi := sizeNonneg m
    have h1 : k = east ∨ k = lead ∨ k = mate ∨ k = spur := by
      cases k with
      | stair i => simp only [s] at h; linarith only [h,Nat.cast_nonneg (α := ℝ) i]
      | _ => simp only [s] at h; simp <;> linarith
    rcases h1 with rfl|rfl|rfl|rfl <;> norm_num [s,w,a,b,rate,lower,due] <;> linarith only [g,powPos m 1]
  · norm_num [s,w,rate]; linarith
  norm_num [s,w,a,b,rate,lower,due];linarith


end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
