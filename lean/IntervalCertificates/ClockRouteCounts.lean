import IntervalCertificates.ClockRouteHead

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node
variable {m j : ℕ}

theorem terminal (hm : 6 ≤ m) :
    ∀ y, restored (A m) (a m) (b m) (s m) (w m) (-box m) (box m) y ↔ (m:ℝ) ≤ y := by
  have cert := batchCertified (L := -box m) (U := box m) (by norm_num : (0:ℝ) ≤ 3)
    (fun _ _ f => familyLine f) (twinGroup hm)
  exact certifiedFit ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))
    (fun i _ => weights hm i) cert (fit hm)

theorem pairRoute (hm : 6 ≤ m) :
    route (forcedMove .pair (A m) (a m) (b m) (s m) (w m) (-box m)) 3 0 m := by
  have snd : selects (A m) (a m) (b m) (s m) (w m) (-box m) 1
      (power m 2) rear west := by
    have q := chosen hm (j := 2) (by decide) (by omega)
    rw [show (↑(2:ℕ):ℝ)-1 = 1 by norm_num] at q
    exact q
  have last : 3 ≤ m := by omega
  have lt : (m:ℝ)-1 < m := by linarith
  refine ⟨1,force (firstChoice hm) (firstPick m) (firstPair hm),_,
    force snd rfl (secondPair hm),_,
    force (chosenStair hm last le_rfl) (indexPick hm last le_rfl lt)
      (latePair hm (by omega) le_rfl lt),rfl⟩

theorem groupRoute (hm : 6 ≤ m) :
    route (forcedMove .group (A m) (a m) (b m) (s m) (w m) (-box m)) 3 0 m := by
  have s3 := chosenStair hm (j := 3) le_rfl (by omega)
  have s4 := chosenStair hm (j := 4) (by omega) (by omega)
  have g3 := indexGroup hm (j := 3) le_rfl (by omega) (by decide) (r := 2) (by norm_num)
  rw [show (↑(3:ℕ):ℝ)-1 = 2 by norm_num] at s3
  rw [show (↑(4:ℕ):ℝ)-1 = 3 by norm_num] at s4
  norm_num at g3
  exact ⟨2,force (firstChoice hm) (firstPick m) (firstGroup hm),3,
    force s3 (indexPick hm le_rfl (by omega) (by norm_num)) g3,_,
    force s4 (indexPick hm (by omega) (by omega) (by norm_num)) (twinGroup hm),rfl⟩

theorem tailSteps (hm : 6 ≤ m) (n k : ℕ) (hk : 4 ≤ k) (total : k+n = m) :
    route (forcedMove .both (A m) (a m) (b m) (s m) (w m) (-box m)) n k m := by
  induction n generalizing k with
  | zero =>
    change (k:ℝ) = m
    simp [← total]
  | succ n ih =>
    have g : 3 ≤ k+1 := by omega
    have q : k+1 ≤ m := by omega
    have lt : (↑(k+1:ℕ):ℝ)-1 < ↑(k+1:ℕ) := by linarith
    have step := force (rule := .both) (chosenStair hm g q) (indexPick hm g q lt)
      (combineLeft (latePair hm (by omega) q lt) (indexGroup hm g q (by omega) lt).2.1)
    rw [show (↑(k+1:ℕ):ℝ)-1 = k by simp] at step
    exact ⟨_,step,ih (k+1) (by omega) (by omega)⟩

theorem bothRoute (hm : 6 ≤ m) :
    route (forcedMove .both (A m) (a m) (b m) (s m) (w m) (-box m)) (m-2) 0 m := by
  have s3 := chosenStair hm (j := 3) le_rfl (by omega)
  rw [show (↑(3:ℕ):ℝ)-1 = 2 by norm_num] at s3
  have g3 := indexGroup hm (j := 3) le_rfl (by omega) (by decide) (r := 2) (by norm_num)
  have e := persist (L := -box m) (U := box m) (fun u _ => weights hm u)
    (fun _ _ f => familyLine f) g3.2.1 (y := 4) (by norm_num)
  have tail4 := tailSteps hm (m-4) 4 le_rfl (by omega)
  rw [show (↑(4:ℕ):ℝ) = 4 by norm_num] at tail4
  rw [show m-2 = m-4+1+1 by omega]
  exact ⟨2,firstBoth hm,4,
    force s3 (indexPick hm le_rfl (by omega) (by norm_num)) (combineLeft (thirdPair hm) e),tail4⟩

/-- Both separate rules finish in three failures. Their union follows the long tail. -/
theorem exactCounts (hm : 6 ≤ m) :
    counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m 3 3 (m-2) :=
  ⟨start hm,terminal hm,count (pairRoute hm),count (groupRoute hm),count (bothRoute hm)⟩

theorem loss (K : ℕ) :
    ∃ m : ℕ, K*3 < m-2 ∧
      counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m 3 3 (m-2) :=
  ⟨3*K+6,by omega,exactCounts (by omega)⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
