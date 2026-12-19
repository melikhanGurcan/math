import IntervalCertificates.ShiftFace
import IntervalCertificates.ShiftCone
import IntervalCertificates.SizeBounds

namespace IntervalCertificates.Axis.DelayBox
noncomputable section

variable {r d a b l h : ℝ}

/-- Sharp simultaneous minima. Every tie belongs to the first case. -/
theorem minimumThree (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10)
    (win : (3*d-8*r)/7 ≤ max (d/3) ((3*d-3*h-2*r)/7)) :
    minimumRows r d a b l h (r + excess r d h) 3 5 := by
  refine ⟨⟨_,displacedWitness lo hi hd.le ha hb hl hh lim⟩,?_,?_⟩
  · have e : excess r d h = max (d/3) ((3*d-3*h-2*r)/7) := by
      unfold excess
      rw [← max_assoc, max_eq_left win]
    rw [e]
    rcases le_total (d/3) ((3*d-3*h-2*r)/7) with t|t
    · rw [max_eq_right t]
      exact ⟨_,_,_,normalizedCapped,scoreCapped r d a b l h,cappedSizes⟩
    · rw [max_eq_left t]
      exact ⟨_,_,_,normalizedABD,scoreInitial r d a b l h,firstSizes⟩
  · intro u p q norm reach
    obtain ⟨hz,hs⟩ := shiftedFace lo hi hd ha hb hl hh lim norm reach
    obtain ⟨α,β,γ,i,j,k,w,x,y,z,s,t,m,n,o,_⟩ :=
      coneDecomposition ha hb hl hh lim norm hz hs reach
    exact (sizesFromWeights i j k w x y z s t m n o).1

theorem minimumFour (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10)
    (win : max (d/3) ((3*d-3*h-2*r)/7) < (3*d-8*r)/7) :
    minimumRows r d a b l h (r + excess r d h) 4 6 := by
  refine ⟨⟨_,displacedWitness lo hi hd.le ha hb hl hh lim⟩,?_,?_⟩
  · rw [excess, ← max_assoc, max_eq_right win.le]
    exact ⟨_,_,_,normalizedFinal,scoreFinal r d a b l h,lastSizes⟩
  · intro u p q norm reach
    obtain ⟨hz,hs⟩ := shiftedFace lo hi hd ha hb hl hh lim norm reach
    obtain ⟨α,β,γ,i,j,k,w,x,y,z,s,t,m,n,o,forced⟩ :=
      coneDecomposition ha hb hl hh lim norm hz hs reach
    have c := forced (lt_of_le_of_lt (le_max_left _ _) win) (lt_of_le_of_lt (le_max_right _ _) win)
    exact (sizesFromWeights i j k w x y z s t m n o).2 (by rw [c]; norm_num)

/-- The extra model row is required precisely in the open quadrant
    d > 12r and h > 2r, intersected with the feasibility domain. -/
theorem fourthRegion (r d h : ℝ) :
    max (d/3) ((3*d-3*h-2*r)/7) < (3*d-8*r)/7 ↔ 12*r < d ∧ 2*r < h := by
  rw [max_lt_iff]
  constructor <;> intro u <;> constructor <;> linarith [u.1,u.2]

/-- The entire plateau at one displacement. -/
theorem plateau (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : ℝ) (gt : 1 < h) : minimumRows (1/2) 7 a b l h (41/14) 4 6 := by
  have w := (fourthRegion (1/2) 7 h).mpr ⟨by norm_num,by linarith⟩
  have z := minimumFour (by norm_num) (by norm_num) (by norm_num) ha hb hl
    (by linarith) (by norm_num [center]) w
  rw [excess, ← max_assoc,max_eq_right w.le] at z
  convert z using 1
  norm_num

theorem sizeJump (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    minimumRows (1/2) 7 a b l 1 (41/14) 3 5 ∧
    minimumRows (1/2) 7 a b l 2 (41/14) 4 6 := by
  refine ⟨?_, plateau a b l ha hb hl 2 (by norm_num)⟩
  have z := minimumThree (r:=1/2) (d:=7) (h:=1) (by norm_num) (by norm_num)
    (by norm_num) ha hb hl (by norm_num) (by norm_num [center]) (by norm_num [max_def])
  convert z using 1
  norm_num [excess,max_def]

end
end IntervalCertificates.Axis.DelayBox
