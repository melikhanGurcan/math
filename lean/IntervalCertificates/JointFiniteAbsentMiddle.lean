import IntervalCertificates.JointFiniteAbsentStart

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem b7_next_320 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+320)) = true := by decide +kernel
theorem b7_next_352 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+352)) = true := by decide +kernel
theorem b7_next_384 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+384)) = true := by decide +kernel
theorem b7_next_416 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+416)) = true := by decide +kernel
theorem b7_next_448 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+448)) = true := by decide +kernel
theorem b7_next_480 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+480)) = true := by decide +kernel
theorem b7_next_512 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+512)) = true := by decide +kernel
theorem b7_next_544 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+544)) = true := by decide +kernel
theorem b7_next_576 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+576)) = true := by decide +kernel
theorem b7_next_608 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+608)) = true := by decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
