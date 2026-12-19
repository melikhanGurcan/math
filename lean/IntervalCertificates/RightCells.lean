import IntervalCertificates.Active

/- A normalized cancellation on the intersection of the adjacent active
   sets is unique. All coefficients below are derived by linear elimination. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private def vector7 : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/20, 1/20, 0, 1/15, 0, 0, 0, 0, 1/20, 0, 1/15, 1/20, 0]

private def mask7 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, u 13, u 14, 0, u 16, 0, 0, 0, 0, u 21, 0, u 23, u 24, 0]

theorem fixed7 (t : ℝ) (lo : -61/15 < t) (hi : t < -23/6)
    (u : Fin 26 → ℝ) (du : reaches t ((0)*t + (7/60)) u) : u = vector7 := by
  obtain ⟨dl,dr⟩ := chordEnds knot6 knot7 lo hi (by intro z h; linarith) du
  have hl := bound6 u dl
  have hr := bound7 u dr
  have hm : u = mask7 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask7,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask7,vector7] <;> linarith only [a,b,c,d,e,f,hn]

private def vector8 : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/10, 0, 0, 1/10, 0, 0, 0, 1/10, 1/10, 0]

private def mask8 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, u 16, 0, 0, u 19, 0, 0, 0, u 23, u 24, 0]

theorem fixed8 (t : ℝ) (lo : -23/6 < t) (hi : t < 20/3)
    (u : Fin 26 → ℝ) (du : reaches t ((1/10)*t + (1/2)) u) : u = vector8 := by
  obtain ⟨dl,dr⟩ := chordEnds knot7 knot8 lo hi (by intro z h; linarith) du
  have hl := bound7 u dl
  have hr := bound8 u dr
  have hm : u = mask8 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask8,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask8,vector8] <;> linarith only [a,b,c,d,e,f,hn]

private def vector9 : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 0, 0, 3/34, 0, 0, 0, 2/17, 3/34, 0, 0, 0, 1/34, 0]

private def mask9 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, u 12, 0, 0, u 15, 0, 0, 0, u 19, u 20, 0, 0, 0, u 24, 0]

theorem fixed9 (t : ℝ) (lo : 20/3 < t) (hi : t < 39/2)
    (u : Fin 26 → ℝ) (du : reaches t ((2/17)*t + (13/34)) u) : u = vector9 := by
  obtain ⟨dl,dr⟩ := chordEnds knot8 knot9 lo hi (by intro z h; linarith) du
  have hl := bound8 u dl
  have hr := bound9 u dr
  have hm : u = mask9 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask9,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask9,vector9] <;> linarith only [a,b,c,d,e,f,hn]

private def vector10 : Fin 26 → ℝ := ![1/17, 0, 0, 0, 0, 0, 0, 1/17, 0, 0, 0, 0, 2/17, 0, 0, 1/17, 0, 0, 0, 3/17, 1/17, 0, 0, 0, 0, 0]

private def mask10 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![u 0, 0, 0, 0, 0, 0, 0, u 7, 0, 0, 0, 0, u 12, 0, 0, u 15, 0, 0, 0, u 19, u 20, 0, 0, 0, 0, 0]

theorem fixed10 (t : ℝ) (lo : 39/2 < t) (hi : t < 64/3)
    (u : Fin 26 → ℝ) (du : reaches t ((3/17)*t + (-13/17)) u) : u = vector10 := by
  obtain ⟨dl,dr⟩ := chordEnds knot9 knot10 lo hi (by intro z h; linarith) du
  have hl := bound9 u dl
  have hr := bound10 u dr
  have hm : u = mask10 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask10,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask10,vector10] <;> linarith only [a,b,c,d,e,f,hn]

private def vector11 : Fin 26 → ℝ := ![1/10, 0, 1/50, 0, 0, 0, 0, 3/25, 0, 0, 0, 0, 7/50, 0, 0, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0]

private def mask11 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![u 0, 0, u 2, 0, 0, 0, 0, u 7, 0, 0, 0, 0, u 12, 0, 0, u 15, 0, 0, 0, u 19, 0, 0, 0, 0, 0, 0]

theorem fixed11 (t : ℝ) (lo : 64/3 < t) (hi : t < 229/8)
    (u : Fin 26 → ℝ) (du : reaches t ((6/25)*t + (-53/25)) u) : u = vector11 := by
  obtain ⟨dl,dr⟩ := chordEnds knot10 knot11 lo hi (by intro z h; linarith) du
  have hl := bound10 u dl
  have hr := bound11 u dr
  have hm : u = mask11 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask11,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask11,vector11] <;> linarith only [a,b,c,d,e,f,hn]

private def vector12 : Fin 26 → ℝ := ![1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0]

private def mask12 (u : Fin 26 → ℝ) : Fin 26 → ℝ := ![u 0, 0, 0, 0, 0, 0, 0, u 7, 0, u 9, 0, 0, u 12, 0, 0, 0, 0, 0, 0, u 19, 0, 0, 0, 0, 0, 0]

theorem fixed12 (t : ℝ) (lo : 229/8 < t) (hi : t < 263/5)
    (u : Fin 26 → ℝ) (du : reaches t ((2/7)*t + (-24/7)) u) : u = vector12 := by
  obtain ⟨dl,dr⟩ := chordEnds knot11 knot12 lo hi (by intro z h; linarith) du
  have hl := bound11 u dl
  have hr := bound12 u dr
  have hm : u = mask12 u := by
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
  norm_num [dot,Fin.sum_univ_succ,mask12,realRows,castVec,sharedRows,sharedW]
    at a b c d e f hn
  refine hm.trans ?_
  funext j
  fin_cases j <;> norm_num [mask12,vector12] <;> linarith only [a,b,c,d,e,f,hn]

end
end IntervalCertificates.Axis
