import IntervalCertificates.JointFiniteAbsentMiddle

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem b7_next_640 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+640)) = true := by decide +kernel
theorem b7_next_672 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+672)) = true := by decide +kernel
theorem b7_next_704 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+704)) = true := by decide +kernel
theorem b7_next_736 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+736)) = true := by decide +kernel
theorem b7_next_768 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+768)) = true := by decide +kernel
theorem b7_next_800 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+800)) = true := by decide +kernel
theorem b7_next_832 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+832)) = true := by decide +kernel
theorem b7_next_864 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+864)) = true := by decide +kernel
theorem b7_next_896 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+896)) = true := by decide +kernel
theorem b7_next_928 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+928)) = true := by decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
