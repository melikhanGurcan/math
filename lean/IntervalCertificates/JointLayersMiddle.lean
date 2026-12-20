import IntervalCertificates.JointLayersData

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 20000000

theorem level8_0
    (old : ∀ d, correct 13 7 (prev d 0) (tab7 (prev d 0))) :
    correct 13 8 0 (tab8 0) := by
  apply Layers.next (r:=7) (b:=13) (p:=f8_0) (q:=b8_0) old
  · decide +kernel
  · decide +kernel

theorem level8_1
    (old : ∀ d, correct 13 7 (prev d 1) (tab7 (prev d 1))) :
    correct 13 8 1 (tab8 1) := by
  apply Layers.next (r:=7) (b:=13) (p:=f8_1) (q:=b8_1) old
  · decide +kernel
  · decide +kernel

theorem level8_2
    (old : ∀ d, correct 13 7 (prev d 2) (tab7 (prev d 2))) :
    correct 13 8 2 (tab8 2) := by
  apply Layers.next (r:=7) (b:=13) (p:=f8_2) (q:=b8_2) old
  · decide +kernel
  · decide +kernel

theorem level8_3
    (old : ∀ d, correct 13 7 (prev d 3) (tab7 (prev d 3))) :
    correct 13 8 3 (tab8 3) := by
  apply Layers.next (r:=7) (b:=13) (p:=f8_3) (q:=b8_3) old
  · decide +kernel
  · decide +kernel

theorem level8_4
    (old : ∀ d, correct 13 7 (prev d 4) (tab7 (prev d 4))) :
    correct 13 8 4 (tab8 4) := by
  apply Layers.next (r:=7) (b:=13) (p:=f8_4) (q:=b8_4) old
  · decide +kernel
  · decide +kernel

theorem level8 (old : ∀ s, correct 13 7 s (tab7 s)) :
    ∀ s, correct 13 8 s (tab8 s) := by
  intro i
  fin_cases i
  · exact level8_0 (fun _ => old _)
  · exact level8_1 (fun _ => old _)
  · exact level8_2 (fun _ => old _)
  · exact level8_3 (fun _ => old _)
  · exact level8_4 (fun _ => old _)

theorem level9_0
    (old : ∀ d, correct 13 8 (prev d 0) (tab8 (prev d 0))) :
    correct 13 9 0 (tab9 0) := by
  apply Layers.next (r:=8) (b:=13) (p:=f9_0) (q:=b9_0) old
  · decide +kernel
  · decide +kernel

theorem level9_1
    (old : ∀ d, correct 13 8 (prev d 1) (tab8 (prev d 1))) :
    correct 13 9 1 (tab9 1) := by
  apply Layers.next (r:=8) (b:=13) (p:=f9_1) (q:=b9_1) old
  · decide +kernel
  · decide +kernel

theorem level9_2
    (old : ∀ d, correct 13 8 (prev d 2) (tab8 (prev d 2))) :
    correct 13 9 2 (tab9 2) := by
  apply Layers.next (r:=8) (b:=13) (p:=f9_2) (q:=b9_2) old
  · decide +kernel
  · decide +kernel

theorem level9_3
    (old : ∀ d, correct 13 8 (prev d 3) (tab8 (prev d 3))) :
    correct 13 9 3 (tab9 3) := by
  apply Layers.next (r:=8) (b:=13) (p:=f9_3) (q:=b9_3) old
  · decide +kernel
  · decide +kernel

theorem level9_4
    (old : ∀ d, correct 13 8 (prev d 4) (tab8 (prev d 4))) :
    correct 13 9 4 (tab9 4) := by
  apply Layers.next (r:=8) (b:=13) (p:=f9_4) (q:=b9_4) old
  · decide +kernel
  · decide +kernel

theorem level9 (old : ∀ s, correct 13 8 s (tab8 s)) :
    ∀ s, correct 13 9 s (tab9 s) := by
  intro i
  fin_cases i
  · exact level9_0 (fun _ => old _)
  · exact level9_1 (fun _ => old _)
  · exact level9_2 (fun _ => old _)
  · exact level9_3 (fun _ => old _)
  · exact level9_4 (fun _ => old _)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
