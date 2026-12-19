import IntervalCertificates.Active

/- A normalized cancellation on the intersection of the adjacent active
   sets is unique. All coefficients below are derived by linear elimination. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private def vector1 : Fin 26 → ℝ := ![0, 1/7, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0, 0]

private def mask1 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, u 1, 0, 0, 0, 0, u 6, 0, u 8, 0, 0, 0, 0, u 13, 0, 0, 0, 0, u 18, 0, 0, 0, 0, 0, 0, 0]

theorem fixed1 (t : ℝ) (lo : -45 < t) (hi : t < -27)
    (u : Fin 26 → ℝ) (du : reaches t ((-2/7)*t + (-20/7)) u) : u = vector1 := by
  obtain ⟨dl,dr⟩ := chordEnds knot0 knot1 lo hi (by intro z h; linarith) du
  have hl := bound0 u dl
  have hr := bound1 u dr
  have hm : u = mask1 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask1,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask1,vector1] <;> linarith only [a,b,c,d,e,f,hn]

private def vector2 : Fin 26 → ℝ := ![0, 4/35, 0, 1/35, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 9/35, 0, 1/35, 0, 0, 0, 0, 0]

private def mask2 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, u 1, 0, u 3, 0, 0, u 6, 0, 0, 0, 0, 0, 0, u 13, 0, 0, 0, 0, u 18, 0, u 20, 0, 0, 0, 0, 0]

theorem fixed2 (t : ℝ) (lo : -27 < t) (hi : t < -50/3)
    (u : Fin 26 → ℝ) (du : reaches t ((-9/35)*t + (-73/35)) u) : u = vector2 := by
  obtain ⟨dl,dr⟩ := chordEnds knot1 knot2 lo hi (by intro z h; linarith) du
  have hl := bound1 u dl
  have hr := bound2 u dr
  have hm : u = mask2 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask2,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask2,vector2] <;> linarith only [a,b,c,d,e,f,hn]

private def vector3 : Fin 26 → ℝ := ![0, 1/10, 0, 1/50, 0, 0, 3/25, 0, 0, 0, 0, 0, 0, 7/50, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0, 0]

private def mask3 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, u 1, 0, u 3, 0, 0, u 6, 0, 0, 0, 0, 0, 0, u 13, u 14, 0, 0, 0, u 18, 0, 0, 0, 0, 0, 0, 0]

theorem fixed3 (t : ℝ) (lo : -50/3 < t) (hi : t < -340/27)
    (u : Fin 26 → ℝ) (du : reaches t ((-6/25)*t + (-9/5)) u) : u = vector3 := by
  obtain ⟨dl,dr⟩ := chordEnds knot2 knot3 lo hi (by intro z h; linarith) du
  have hl := bound2 u dl
  have hr := bound3 u dr
  have hm : u = mask3 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask3,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask3,vector3] <;> linarith only [a,b,c,d,e,f,hn]

private def vector4 : Fin 26 → ℝ := ![0, 1/17, 0, 0, 0, 0, 1/17, 0, 0, 0, 0, 0, 0, 2/17, 1/17, 0, 0, 0, 3/17, 0, 0, 1/17, 0, 0, 0, 0]

private def mask4 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, u 1, 0, 0, 0, 0, u 6, 0, 0, 0, 0, 0, 0, u 13, u 14, 0, 0, 0, u 18, 0, 0, u 21, 0, 0, 0, 0]

theorem fixed4 (t : ℝ) (lo : -340/27 < t) (hi : t < -21/2)
    (u : Fin 26 → ℝ) (du : reaches t ((-3/17)*t + (-1)) u) : u = vector4 := by
  obtain ⟨dl,dr⟩ := chordEnds knot3 knot4 lo hi (by intro z h; linarith) du
  have hl := bound3 u dl
  have hr := bound4 u dr
  have hm : u = mask4 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask4,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask4,vector4] <;> linarith only [a,b,c,d,e,f,hn]

private def vector5 : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 3/34, 0, 0, 0, 2/17, 0, 0, 3/34, 0, 0, 0, 1/34]

private def mask5 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, u 13, u 14, 0, 0, 0, u 18, 0, 0, u 21, 0, 0, 0, u 25]

theorem fixed5 (t : ℝ) (lo : -21/2 < t) (hi : t < -14/3)
    (u : Fin 26 → ℝ) (du : reaches t ((-2/17)*t + (-13/34)) u) : u = vector5 := by
  obtain ⟨dl,dr⟩ := chordEnds knot4 knot5 lo hi (by intro z h; linarith) du
  have hl := bound4 u dl
  have hr := bound5 u dr
  have hm : u = mask5 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask5,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask5,vector5] <;> linarith only [a,b,c,d,e,f,hn]

private def vector6 : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/12, 1/12, 0, 1/36, 0, 1/12, 0, 0, 1/12, 0, 1/36, 0, 0]

private def mask6 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, u 13, u 14, 0, u 16, 0, u 18, 0, 0, u 21, 0, u 23, 0, 0]

theorem fixed6 (t : ℝ) (lo : -14/3 < t) (hi : t < -61/15)
    (u : Fin 26 → ℝ) (du : reaches t ((-1/12)*t + (-2/9)) u) : u = vector6 := by
  obtain ⟨dl,dr⟩ := chordEnds knot5 knot6 lo hi (by intro z h; linarith) du
  have hl := bound5 u dl
  have hr := bound6 u dr
  have hm : u = mask6 u := by
    funext j
    fin_cases j <;> first | rfl | exact hl _ rfl | exact hr _ rfl
  have hc := du.1
  have hn := du.2.1
  rw [hm] at hc hn
  have a := hc.2 ⟨0,by decide⟩
  have b := hc.2 ⟨1,by decide⟩
  have c := hc.2 ⟨2,by decide⟩
  have d := hc.2 ⟨3,by decide⟩
  have e := hc.2 ⟨4,by decide⟩
  have f := hc.2 ⟨5,by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask6,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask6,vector6] <;> linarith only [a,b,c,d,e,f,hn]

end
end IntervalCertificates.Axis
