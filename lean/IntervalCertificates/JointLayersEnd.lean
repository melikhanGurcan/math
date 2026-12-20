import IntervalCertificates.JointLayersData

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 20000000

theorem level11_1
    (old : ∀ d, correct 13 10 (prev d 1) (tab10 (prev d 1))) :
    correct 13 11 1 (tab11 1) := by
  apply Layers.next (r:=10) (b:=13) (p:=f11_1) (q:=b11_1) old
  · decide +kernel
  · decide +kernel

theorem level11_3
    (old : ∀ d, correct 13 10 (prev d 3) (tab10 (prev d 3))) :
    correct 13 11 3 (tab11 3) := by
  apply Layers.next (r:=10) (b:=13) (p:=f11_3) (q:=b11_3) old
  · decide +kernel
  · decide +kernel

theorem level12_2
    (old : ∀ d, correct 13 11 (prev d 2) (tab11 (prev d 2))) :
    correct 13 12 2 (tab12 2) := by
  apply Layers.next (r:=11) (b:=13) (p:=f12_2) (q:=b12_2) old
  · decide +kernel
  · decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
