import IntervalCertificates.ClockSplitSkipPivot

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Skip
open Finset Stair
noncomputable section
open Node

variable {m i j : ℕ}

theorem groupRoute (hm : 3 ≤ m) :
    route (forcedMove .group (A m) (a m) (b m) (s m) (w m) (-box m)) 2 0 m := by
  have one : 1 ≤ m := by omega
  have two : 2 ≤ m := by omega
  have second : selects (A m) (a m) (b m) (s m) (w m) (-box m) 1
      (power m 2) (mid 2) zero := by
    have e := chosen hm (show 1 ≤ 2 by omega) two
    norm_num at e
    exact e
  have g := groupStep hm (show 1 ≠ (2:ℕ) by decide) le_rfl one (r := 0) (by norm_num)
  rw [Nat.cast_one] at g
  exact ⟨1,force (firstChoice hm) (leftPick le_rfl one (by norm_num)) g,
    _,force second (leftPick (by omega) two (by norm_num)) (skipped hm),rfl⟩

variable {rule : Rule}
theorem continueMove {r x : ℝ} (hm : 3 ≤ m) (hj : 3 ≤ j) (jm : j ≤ m)
    (kind : rule = .pair ∨ rule = .both) (lt : r < j)
    (sel : selects (A m) (a m) (b m) (s m) (w m) (-box m) r x (mid j) zero) :
    forcedMove rule (A m) (a m) (b m) (s m) (w m) (-box m) r j := by
  have one : 1 ≤ j := by omega
  refine force sel (leftPick one jm lt) ?_
  rcases kind with rfl|rfl
  · exact laterJump hj jm lt
  exact combineLeft (laterJump hj jm lt) (groupStep hm (by omega) one jm lt).2.1

theorem tailSteps (hm : 3 ≤ m) (kind : rule = .pair ∨ rule = .both)
    (n k : ℕ) (hk : 3 ≤ k) (total : k+n = m) :
    route (forcedMove rule (A m) (a m) (b m) (s m) (w m) (-box m)) n k m := by
  induction n generalizing k with
  | zero =>
    change (k:ℝ) = m
    simp [← total]
  | succ n ih =>
    have q : k+1 ≤ m := by omega
    have sel := chosen hm (show 1 ≤ k+1 by omega) q
    have step := continueMove hm (by omega) q kind (by linarith) sel
    rw [show (↑(k+1:ℕ):ℝ)-1 = k by simp] at step
    exact ⟨_,step,ih (k+1) (by omega) (by omega)⟩

theorem longRoute (hm : 3 ≤ m) (kind : rule = .pair ∨ rule = .both) :
    route (forcedMove rule (A m) (a m) (b m) (s m) (w m) (-box m)) (m-1) 0 m := by
  have one : 1 ≤ m := by omega
  have first : forcedMove rule (A m) (a m) (b m) (s m) (w m) (-box m) 0 (7/3) := by
    refine force (firstChoice hm) (leftPick le_rfl one (by norm_num)) ?_
    rcases kind with rfl|rfl
    · exact firstJump hm
    have g := groupStep hm (show 1 ≠ (2:ℕ) by decide) le_rfl one (r := 0) (by norm_num)
    exact combineLeft (firstJump hm)
      (persist (L := -box m) (U := box m) (fun u _ => weights m u) (fun _ _ f => familyLine f)
        g.2.1 (by norm_num))
  have second := continueMove hm le_rfl hm kind (by norm_num) (afterSkip hm)
  rw [show m-1 = (m-3)+1+1 by omega]
  exact ⟨_,first,_,second,tailSteps hm kind (m-3) 3 le_rfl (by omega)⟩

/-- Taking the larger of the two proposed jumps can skip the only
    early encounter with a useful repeated slope. -/
theorem allCounts (hm : 3 ≤ m) :
    counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m (m-1) 2 (m-1) :=
  ⟨start hm,terminal hm,count (longRoute hm (Or.inl rfl)),
    count (groupRoute hm),count (longRoute hm (Or.inr rfl))⟩

theorem loss (K : ℕ) :
    ∃ m : ℕ, K*2 < m-1 ∧
      counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m (m-1) 2 (m-1) :=
  ⟨2*K+3,by omega,allCounts (by omega)⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Skip
