import IntervalCertificates.JointLayersData

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 20000000

theorem level1_0
    (old : ∀ d, correct 13 0 (prev d 0) (tab0 (prev d 0))) :
    correct 13 1 0 (tab1 0) := by
  apply Layers.next (r:=0) (b:=13) (p:=f1_0) (q:=b1_0) old
  · decide +kernel
  · decide +kernel

theorem level1_1
    (old : ∀ d, correct 13 0 (prev d 1) (tab0 (prev d 1))) :
    correct 13 1 1 (tab1 1) := by
  apply Layers.next (r:=0) (b:=13) (p:=f1_1) (q:=b1_1) old
  · decide +kernel
  · decide +kernel

theorem level1_2
    (old : ∀ d, correct 13 0 (prev d 2) (tab0 (prev d 2))) :
    correct 13 1 2 (tab1 2) := by
  apply Layers.next (r:=0) (b:=13) (p:=f1_2) (q:=b1_2) old
  · decide +kernel
  · decide +kernel

theorem level1_3
    (old : ∀ d, correct 13 0 (prev d 3) (tab0 (prev d 3))) :
    correct 13 1 3 (tab1 3) := by
  apply Layers.next (r:=0) (b:=13) (p:=f1_3) (q:=b1_3) old
  · decide +kernel
  · decide +kernel

theorem level1_4
    (old : ∀ d, correct 13 0 (prev d 4) (tab0 (prev d 4))) :
    correct 13 1 4 (tab1 4) := by
  apply Layers.next (r:=0) (b:=13) (p:=f1_4) (q:=b1_4) old
  · decide +kernel
  · decide +kernel

theorem level1 (old : ∀ s, correct 13 0 s (tab0 s)) :
    ∀ s, correct 13 1 s (tab1 s) := by
  intro i
  fin_cases i
  · exact level1_0 (fun _ => old _)
  · exact level1_1 (fun _ => old _)
  · exact level1_2 (fun _ => old _)
  · exact level1_3 (fun _ => old _)
  · exact level1_4 (fun _ => old _)

theorem level2_0
    (old : ∀ d, correct 13 1 (prev d 0) (tab1 (prev d 0))) :
    correct 13 2 0 (tab2 0) := by
  apply Layers.next (r:=1) (b:=13) (p:=f2_0) (q:=b2_0) old
  · decide +kernel
  · decide +kernel

theorem level2_1
    (old : ∀ d, correct 13 1 (prev d 1) (tab1 (prev d 1))) :
    correct 13 2 1 (tab2 1) := by
  apply Layers.next (r:=1) (b:=13) (p:=f2_1) (q:=b2_1) old
  · decide +kernel
  · decide +kernel

theorem level2_2
    (old : ∀ d, correct 13 1 (prev d 2) (tab1 (prev d 2))) :
    correct 13 2 2 (tab2 2) := by
  apply Layers.next (r:=1) (b:=13) (p:=f2_2) (q:=b2_2) old
  · decide +kernel
  · decide +kernel

theorem level2_3
    (old : ∀ d, correct 13 1 (prev d 3) (tab1 (prev d 3))) :
    correct 13 2 3 (tab2 3) := by
  apply Layers.next (r:=1) (b:=13) (p:=f2_3) (q:=b2_3) old
  · decide +kernel
  · decide +kernel

theorem level2_4
    (old : ∀ d, correct 13 1 (prev d 4) (tab1 (prev d 4))) :
    correct 13 2 4 (tab2 4) := by
  apply Layers.next (r:=1) (b:=13) (p:=f2_4) (q:=b2_4) old
  · decide +kernel
  · decide +kernel

theorem level2 (old : ∀ s, correct 13 1 s (tab1 s)) :
    ∀ s, correct 13 2 s (tab2 s) := by
  intro i
  fin_cases i
  · exact level2_0 (fun _ => old _)
  · exact level2_1 (fun _ => old _)
  · exact level2_2 (fun _ => old _)
  · exact level2_3 (fun _ => old _)
  · exact level2_4 (fun _ => old _)

theorem level3_0
    (old : ∀ d, correct 13 2 (prev d 0) (tab2 (prev d 0))) :
    correct 13 3 0 (tab3 0) := by
  apply Layers.next (r:=2) (b:=13) (p:=f3_0) (q:=b3_0) old
  · decide +kernel
  · decide +kernel

theorem level3_1
    (old : ∀ d, correct 13 2 (prev d 1) (tab2 (prev d 1))) :
    correct 13 3 1 (tab3 1) := by
  apply Layers.next (r:=2) (b:=13) (p:=f3_1) (q:=b3_1) old
  · decide +kernel
  · decide +kernel

theorem level3_2
    (old : ∀ d, correct 13 2 (prev d 2) (tab2 (prev d 2))) :
    correct 13 3 2 (tab3 2) := by
  apply Layers.next (r:=2) (b:=13) (p:=f3_2) (q:=b3_2) old
  · decide +kernel
  · decide +kernel

theorem level3_3
    (old : ∀ d, correct 13 2 (prev d 3) (tab2 (prev d 3))) :
    correct 13 3 3 (tab3 3) := by
  apply Layers.next (r:=2) (b:=13) (p:=f3_3) (q:=b3_3) old
  · decide +kernel
  · decide +kernel

theorem level3_4
    (old : ∀ d, correct 13 2 (prev d 4) (tab2 (prev d 4))) :
    correct 13 3 4 (tab3 4) := by
  apply Layers.next (r:=2) (b:=13) (p:=f3_4) (q:=b3_4) old
  · decide +kernel
  · decide +kernel

theorem level3 (old : ∀ s, correct 13 2 s (tab2 s)) :
    ∀ s, correct 13 3 s (tab3 s) := by
  intro i
  fin_cases i
  · exact level3_0 (fun _ => old _)
  · exact level3_1 (fun _ => old _)
  · exact level3_2 (fun _ => old _)
  · exact level3_3 (fun _ => old _)
  · exact level3_4 (fun _ => old _)

theorem level4_0
    (old : ∀ d, correct 13 3 (prev d 0) (tab3 (prev d 0))) :
    correct 13 4 0 (tab4 0) := by
  apply Layers.next (r:=3) (b:=13) (p:=f4_0) (q:=b4_0) old
  · decide +kernel
  · decide +kernel

theorem level4_1
    (old : ∀ d, correct 13 3 (prev d 1) (tab3 (prev d 1))) :
    correct 13 4 1 (tab4 1) := by
  apply Layers.next (r:=3) (b:=13) (p:=f4_1) (q:=b4_1) old
  · decide +kernel
  · decide +kernel

theorem level4_2
    (old : ∀ d, correct 13 3 (prev d 2) (tab3 (prev d 2))) :
    correct 13 4 2 (tab4 2) := by
  apply Layers.next (r:=3) (b:=13) (p:=f4_2) (q:=b4_2) old
  · decide +kernel
  · decide +kernel

theorem level4_3
    (old : ∀ d, correct 13 3 (prev d 3) (tab3 (prev d 3))) :
    correct 13 4 3 (tab4 3) := by
  apply Layers.next (r:=3) (b:=13) (p:=f4_3) (q:=b4_3) old
  · decide +kernel
  · decide +kernel

theorem level4_4
    (old : ∀ d, correct 13 3 (prev d 4) (tab3 (prev d 4))) :
    correct 13 4 4 (tab4 4) := by
  apply Layers.next (r:=3) (b:=13) (p:=f4_4) (q:=b4_4) old
  · decide +kernel
  · decide +kernel

theorem level4 (old : ∀ s, correct 13 3 s (tab3 s)) :
    ∀ s, correct 13 4 s (tab4 s) := by
  intro i
  fin_cases i
  · exact level4_0 (fun _ => old _)
  · exact level4_1 (fun _ => old _)
  · exact level4_2 (fun _ => old _)
  · exact level4_3 (fun _ => old _)
  · exact level4_4 (fun _ => old _)

theorem level5_0
    (old : ∀ d, correct 13 4 (prev d 0) (tab4 (prev d 0))) :
    correct 13 5 0 (tab5 0) := by
  apply Layers.next (r:=4) (b:=13) (p:=f5_0) (q:=b5_0) old
  · decide +kernel
  · decide +kernel

theorem level5_1
    (old : ∀ d, correct 13 4 (prev d 1) (tab4 (prev d 1))) :
    correct 13 5 1 (tab5 1) := by
  apply Layers.next (r:=4) (b:=13) (p:=f5_1) (q:=b5_1) old
  · decide +kernel
  · decide +kernel

theorem level5_2
    (old : ∀ d, correct 13 4 (prev d 2) (tab4 (prev d 2))) :
    correct 13 5 2 (tab5 2) := by
  apply Layers.next (r:=4) (b:=13) (p:=f5_2) (q:=b5_2) old
  · decide +kernel
  · decide +kernel

theorem level5_3
    (old : ∀ d, correct 13 4 (prev d 3) (tab4 (prev d 3))) :
    correct 13 5 3 (tab5 3) := by
  apply Layers.next (r:=4) (b:=13) (p:=f5_3) (q:=b5_3) old
  · decide +kernel
  · decide +kernel

theorem level5_4
    (old : ∀ d, correct 13 4 (prev d 4) (tab4 (prev d 4))) :
    correct 13 5 4 (tab5 4) := by
  apply Layers.next (r:=4) (b:=13) (p:=f5_4) (q:=b5_4) old
  · decide +kernel
  · decide +kernel

theorem level5 (old : ∀ s, correct 13 4 s (tab4 s)) :
    ∀ s, correct 13 5 s (tab5 s) := by
  intro i
  fin_cases i
  · exact level5_0 (fun _ => old _)
  · exact level5_1 (fun _ => old _)
  · exact level5_2 (fun _ => old _)
  · exact level5_3 (fun _ => old _)
  · exact level5_4 (fun _ => old _)

theorem level6_0
    (old : ∀ d, correct 13 5 (prev d 0) (tab5 (prev d 0))) :
    correct 13 6 0 (tab6 0) := by
  apply Layers.next (r:=5) (b:=13) (p:=f6_0) (q:=b6_0) old
  · decide +kernel
  · decide +kernel

theorem level6_1
    (old : ∀ d, correct 13 5 (prev d 1) (tab5 (prev d 1))) :
    correct 13 6 1 (tab6 1) := by
  apply Layers.next (r:=5) (b:=13) (p:=f6_1) (q:=b6_1) old
  · decide +kernel
  · decide +kernel

theorem level6_2
    (old : ∀ d, correct 13 5 (prev d 2) (tab5 (prev d 2))) :
    correct 13 6 2 (tab6 2) := by
  apply Layers.next (r:=5) (b:=13) (p:=f6_2) (q:=b6_2) old
  · decide +kernel
  · decide +kernel

theorem level6_3
    (old : ∀ d, correct 13 5 (prev d 3) (tab5 (prev d 3))) :
    correct 13 6 3 (tab6 3) := by
  apply Layers.next (r:=5) (b:=13) (p:=f6_3) (q:=b6_3) old
  · decide +kernel
  · decide +kernel

theorem level6_4
    (old : ∀ d, correct 13 5 (prev d 4) (tab5 (prev d 4))) :
    correct 13 6 4 (tab6 4) := by
  apply Layers.next (r:=5) (b:=13) (p:=f6_4) (q:=b6_4) old
  · decide +kernel
  · decide +kernel

theorem level6 (old : ∀ s, correct 13 5 s (tab5 s)) :
    ∀ s, correct 13 6 s (tab6 s) := by
  intro i
  fin_cases i
  · exact level6_0 (fun _ => old _)
  · exact level6_1 (fun _ => old _)
  · exact level6_2 (fun _ => old _)
  · exact level6_3 (fun _ => old _)
  · exact level6_4 (fun _ => old _)

theorem level7_0
    (old : ∀ d, correct 13 6 (prev d 0) (tab6 (prev d 0))) :
    correct 13 7 0 (tab7 0) := by
  apply Layers.next (r:=6) (b:=13) (p:=f7_0) (q:=b7_0) old
  · decide +kernel
  · decide +kernel

theorem level7_1
    (old : ∀ d, correct 13 6 (prev d 1) (tab6 (prev d 1))) :
    correct 13 7 1 (tab7 1) := by
  apply Layers.next (r:=6) (b:=13) (p:=f7_1) (q:=b7_1) old
  · decide +kernel
  · decide +kernel

theorem level7_2
    (old : ∀ d, correct 13 6 (prev d 2) (tab6 (prev d 2))) :
    correct 13 7 2 (tab7 2) := by
  apply Layers.next (r:=6) (b:=13) (p:=f7_2) (q:=b7_2) old
  · decide +kernel
  · decide +kernel

theorem level7_3
    (old : ∀ d, correct 13 6 (prev d 3) (tab6 (prev d 3))) :
    correct 13 7 3 (tab7 3) := by
  apply Layers.next (r:=6) (b:=13) (p:=f7_3) (q:=b7_3) old
  · decide +kernel
  · decide +kernel

theorem level7_4
    (old : ∀ d, correct 13 6 (prev d 4) (tab6 (prev d 4))) :
    correct 13 7 4 (tab7 4) := by
  apply Layers.next (r:=6) (b:=13) (p:=f7_4) (q:=b7_4) old
  · decide +kernel
  · decide +kernel

theorem level7 (old : ∀ s, correct 13 6 s (tab6 s)) :
    ∀ s, correct 13 7 s (tab7 s) := by
  intro i
  fin_cases i
  · exact level7_0 (fun _ => old _)
  · exact level7_1 (fun _ => old _)
  · exact level7_2 (fun _ => old _)
  · exact level7_3 (fun _ => old _)
  · exact level7_4 (fun _ => old _)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
