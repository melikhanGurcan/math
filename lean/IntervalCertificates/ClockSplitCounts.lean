import IntervalCertificates.ClockSplitMerged
import IntervalCertificates.ClockSplitPivot
import IntervalCertificates.ClockSplitPolicy

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
open Finset Stair
noncomputable section
open Row
variable {m j : ℕ}

section
open Merged
theorem Merged.rightPick (m j : ℕ) (r : ℝ) :
    pick (rows m) (a m) (b m) s (w m) r zero (mid j) = 1 := by
  unfold pick
  rw [if_neg]
  · rfl
  rintro ⟨u,_,h,_⟩
  cases u <;> norm_num [s] at h

theorem Merged.firstChoice (hm : 1 ≤ m) :
    selects (rows m) (a m) (b m) s (w m) (-box m) 0 (power m 1) zero (mid 1) := by
  simpa using chosen le_rfl hm

theorem Merged.allCounts (hm : 1 ≤ m) :
    counts (rows m) (a m) (b m) s (w m) (-box m) (box m) m m 1 1 := by
  refine ⟨start m,(separation hm).2.2,count (unitRoute _ _ _ _ _ _ _ ?_),count ?_,count ?_⟩
  · intro j hj jm
    exact force (chosen hj jm) (rightPick m j _) (pairStep hj jm)
  · exact ⟨_,force (firstChoice hm) (rightPick m 1 0) (groupStep hm),rfl⟩
  have h := (firstChoice hm).1
  have ok := (weighted ((neg_nonpos.mpr (sizeNonneg m)).trans (sizeNonneg m))).mp (fit m)
  have clear : satisfies (cuts (rows m) (a m) (b m) s (w m) zero (mid 1)) m :=
    fun d t c => ok d t (cutLine h.1 h.2.1 h.2.2.2.1 c)
  exact ⟨_,force (firstChoice hm) (rightPick m 1 0) (combineRight clear (groupStep hm)),rfl⟩
end

section
open Mirror
theorem Mirror.leftPick (hj : 1 ≤ j) (jm : j ≤ m) {r : ℝ} (lt : r < j) :
    pick (A m) (a m) (b m) (s m) (w m) r (mid j) zero = s m (mid j) := by
  unfold pick
  rw [if_pos]
  obtain ⟨d,t,_,_,hd,ht,p,e⟩ := witness hj jm
  refine ⟨other,inOther m,(middle hj jm).1,?_⟩
  rw [← hd,← ht,e]
  exact mul_lt_mul_of_pos_left lt p

theorem Mirror.atTurn (hm : 2 ≤ m) :
    satisfies (family (A m) (a m) (b m) (s m) (w m) (s m (mid 1))) (turn m) := by
  have one : 1 ≤ m := by omega
  exact persist (L := -box m) (U := box m) (fun u _ => weights m u)
    (fun _ _ f => familyLine f) (groupStep le_rfl one).2.1 (by simpa using (oneLt hm).le)

theorem Mirror.allCounts (hm : 2 ≤ m) :
    counts (A m) (a m) (b m) (s m) (w m) (-box m) (box m) m 2 m 2 := by
  have one : 1 ≤ m := by omega
  have left := leftPick le_rfl one (r := 0) (by norm_num)
  have lastPick := leftPick one le_rfl (turnBounds hm).2
  refine ⟨start m,terminal m,count ?_,count (unitRoute _ _ _ _ _ _ _ ?_),count ?_⟩
  · exact ⟨_,force (firstChoice one) left (firstJump hm),
      _,force (secondChoice hm) lastPick (secondJump hm),rfl⟩
  · intro j hj jm
    exact force (chosen hj jm) (leftPick hj jm (by linarith)) (groupStep hj jm)
  exact ⟨_,force (firstChoice one) left (combineLeft (firstJump hm) (atTurn hm)),
    _,force (secondChoice hm) lastPick
      (combineLeft (secondJump hm) (groupStep one le_rfl).2.1),rfl⟩
end

/-- On the same-size parameter, both directional ratios exceed any
    prescribed natural factor. The examples have different row counts. -/
theorem unbounded (K : ℕ) :
    ∃ m : ℕ, K*1 < m ∧ K*2 < m ∧
      counts (rows m) (Merged.a m) (Merged.b m) Merged.s (Merged.w m)
        (-box m) (box m) m m 1 1 ∧
      counts (Mirror.A m) (Mirror.a m) (Mirror.b m) (Mirror.s m) (Mirror.w m)
        (-box m) (box m) m 2 m 2 := by
  exact ⟨2*K+2,by omega,by omega,Merged.allCounts (by omega),Mirror.allCounts (by omega)⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
