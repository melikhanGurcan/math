import IntervalCertificates.ClockUniqueTests

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
open Finset
noncomputable section

set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def Step (rule : Rule) (r y : ℤ) :=
  forcedMove rule A a b s w (-U) r y

theorem pair0 : Step .pair 0 1 :=
  force (rule := .pair) p0 (left (i := 1) (by decide))
    (viaTop (i := 1) (y := 1) (by decide) (cutPass (by decide +kernel)) (by decide))

theorem pair1 : Step .pair 1 5 :=
  force (rule := .pair) p1 (none (by decide))
    (viaBot (k := 6) (y := 5) (by decide) (cutPass (by decide +kernel)) (by decide))

theorem lastCut : batch (cuts A a b s w 12 1) ((5:ℤ):ℝ) ((6:ℤ):ℝ) :=
  viaTop (i := 0) (by decide) (cutPass (by decide +kernel)) (by decide)

theorem pair5 : Step .pair 5 6 :=
  force (rule := .pair) p5 (left (i := 0) (by decide)) lastCut

theorem firstGroup : batch (family A a b s w (s 3)) ((0:ℤ):ℝ) ((2:ℤ):ℝ) :=
  viaGroup (i := 1) (k := 2) (by decide) (groupPass (by decide +kernel)) (by decide)

theorem group0 : Step .group 0 2 :=
  force (rule := .group) p0 (left (i := 1) (by decide)) firstGroup

theorem group2 : Step .group 2 3 :=
  force (rule := .group) p2 (left (i := 0) (by decide))
    (viaGroup (i := 0) (k := 1) (y := 3) (by decide) (groupPass (by decide +kernel)) (by decide))

theorem group3 : Step .group 3 6 :=
  force (rule := .group) p3 (left (i := 0) (by decide))
    (viaGroup (i := 0) (k := 1) (y := 6) (by decide) (groupPass (by decide +kernel)) (by decide))

theorem both0 : Step .both 0 2 :=
  force (rule := .both) p0 (left (i := 1) (by decide))
    (combineRight (cutPass (by decide +kernel)) firstGroup)

theorem both2 : Step .both 2 4 :=
  force (rule := .both) p2 (left (i := 0) (by decide))
    (combineLeft (viaBot (k := 8) (y := 4) (by decide) (cutPass (by decide +kernel)) (by decide))
      (groupPass (by decide +kernel)))

theorem both4 : Step .both 4 5 :=
  force (rule := .both) p4 (left (i := 0) (by decide))
    (combineLeft (viaTop (i := 0) (y := 5) (by decide) (cutPass (by decide +kernel)) (by decide))
      (groupPass (by decide +kernel)))

theorem both5 : Step .both 5 6 :=
  force (rule := .both) p5 (left (i := 0) (by decide))
    (combineLeft lastCut (groupPass (by decide +kernel)))

theorem optimum : ∀ y, restored A a b s w (-U) U y ↔ 6 ≤ y := by
  have c := batchCertified (L := -U) (U := U) (by norm_num : (0:ℝ) ≤ ((5:ℤ):ℝ))
    (fun _ _ f => cutLine (mem 12) (mem 1) p5.1.2.2.2.1 f) lastCut
  norm_num at c
  exact certifiedFit span positive c fit

/-- Pairwise distinct slopes and unique maximizing pairs at every failure
    are compatible with losing strictly to both separate rules. -/
theorem exactCounts : Function.Injective s ∧ counts A a b s w (-U) U 6 3 3 4 := by
  have hP : route (forcedMove .pair A a b s w (-U)) 3 ((0:ℤ):ℝ) ((6:ℤ):ℝ) :=
    ⟨_,pair0,_,pair1,_,pair5,rfl⟩
  have hG : route (forcedMove .group A a b s w (-U)) 3 ((0:ℤ):ℝ) ((6:ℤ):ℝ) :=
    ⟨_,group0,_,group2,_,group3,rfl⟩
  have hC : route (forcedMove .both A a b s w (-U)) 4 ((0:ℤ):ℝ) ((6:ℤ):ℝ) :=
    ⟨_,both0,_,both2,_,both4,_,both5,rfl⟩
  norm_num at hP hG hC
  exact ⟨distinct,start,optimum,count hP,count hG,count hC⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
