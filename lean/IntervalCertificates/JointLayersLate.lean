import IntervalCertificates.JointLayersData

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 20000000

theorem level10_0
    (old : ∀ d, correct 13 9 (prev d 0) (tab9 (prev d 0))) :
    correct 13 10 0 (tab10 0) := by
  apply Layers.next (r:=9) (b:=13) (p:=f10_0) (q:=b10_0) old
  · decide +kernel
  · decide +kernel

theorem level10_1
    (old : ∀ d, correct 13 9 (prev d 1) (tab9 (prev d 1))) :
    correct 13 10 1 (tab10 1) := by
  apply Layers.next (r:=9) (b:=13) (p:=f10_1) (q:=b10_1) old
  · decide +kernel
  · decide +kernel

theorem level10_2
    (old : ∀ d, correct 13 9 (prev d 2) (tab9 (prev d 2))) :
    correct 13 10 2 (tab10 2) := by
  apply Layers.next (r:=9) (b:=13) (p:=f10_2) (q:=b10_2) old
  · decide +kernel
  · decide +kernel

theorem level10_3
    (old : ∀ d, correct 13 9 (prev d 3) (tab9 (prev d 3))) :
    correct 13 10 3 (tab10 3) := by
  apply Layers.next (r:=9) (b:=13) (p:=f10_3) (q:=b10_3) old
  · decide +kernel
  · decide +kernel

theorem level10_4
    (old : ∀ d, correct 13 9 (prev d 4) (tab9 (prev d 4))) :
    correct 13 10 4 (tab10 4) := by
  apply Layers.next (r:=9) (b:=13) (p:=f10_4) (q:=b10_4) old
  · decide +kernel
  · decide +kernel

theorem level10 (old : ∀ s, correct 13 9 s (tab9 s)) :
    ∀ s, correct 13 10 s (tab10 s) := by
  intro i
  fin_cases i
  · exact level10_0 (fun _ => old _)
  · exact level10_1 (fun _ => old _)
  · exact level10_2 (fun _ => old _)
  · exact level10_3 (fun _ => old _)
  · exact level10_4 (fun _ => old _)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
