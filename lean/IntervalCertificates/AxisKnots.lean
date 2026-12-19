import IntervalCertificates.SharedCells

/- Exact rational witnesses for the missing knots and interior samples.
   Each colour has its own feasible point at a strictly smaller radius
   after all rows of that colour are removed. -/
namespace IntervalCertificates.Axis
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private def xknot0 : Fin 6 → ℚ := ![10, 18, 4, -5, -7, 9]
private def uknot0 : Fin 26 → ℚ := ![0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private def colourknot0 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
private def hknot0 : Fin 5 → ℚ := ![0, 149/22, 332/35, 23/4, 7/60]
private def yknot0 : Fin 5 → Fin 6 → ℚ :=
  ![![140, 0, 0, -5, 53, 9], ![10, 74/11, 85/11, -637/22, -62/11, -9], ![10, 18, 428/35, -5, -53/5, 81/35], ![10, 27/4, -69/4, -5, -7, 53/4], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem knot0 : sharedAt (-45) (10) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-45))) (castVec sharedW)
      (((10) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-45)) sharedW (10) xknot0 uknot0
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-45)) sharedW (10) colourknot0
        hknot0 yknot0 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot1 : Fin 6 → ℚ := ![10, 18, 100/7, -5, -7, -27/7]
private def uknot1 : Fin 26 → ℚ := ![0, 1/7, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0, 0]
private def colourknot1 : Fin 26 → Fin 5 := ![0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
private def hknot1 : Fin 5 → ℚ := ![0, 7/2, 58/13, 11/5, 7/60]
private def yknot1 : Fin 5 → Fin 6 → ℚ :=
  ![![77, 18, 0, -5, 26, 0], ![10, 10, 11, -35/2, -4, -9], ![10, 414/13, 20, -5, -127/13, -9], ![10, 35/3, -109/15, -8/15, -86/15, 29/5], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem knot1 : sharedAt (-27) (34/7) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-27))) (castVec sharedW)
      (((34/7) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-27)) sharedW (34/7) xknot1 uknot1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-27)) sharedW (34/7) colourknot1
        hknot1 yknot1 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot2 : Fin 6 → ℚ := ![10, 18, 232/15, -5, -74/15, -37/5]
private def uknot2 : Fin 26 → ℚ := ![0, 1/10, 0, 1/50, 0, 0, 3/25, 0, 0, 0, 0, 0, 0, 7/50, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0, 0]
private def colourknot2 : Fin 26 → Fin 6 := ![0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0]
private def hknot2 : Fin 6 → ℚ := ![0, 19/9, 107/66, 7/6, 19/9, 7/60]
private def yknot2 : Fin 6 → Fin 6 → ℚ :=
  ![![46, 18, 0, -5, 47/3, 0], ![10, 202/9, 152/9, -5, -50/9, -77/9], ![10, 392/33, 425/33, -721/66, -101/33, -9], ![10, 35/3, 1, 1/2, -11/3, 5/3], ![10, -18, 152/9, -5, -50/9, -77/9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem knot2 : sharedAt (-50/3) (11/5) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-50/3))) (castVec sharedW)
      (((11/5) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-50/3)) sharedW (11/5) xknot2 uknot2
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-50/3)) sharedW (11/5) colourknot2
        hknot2 yknot2 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot3 : Fin 6 → ℚ := ![10, 18, 400/27, -5, -98/27, -71/9]
private def uknot3 : Fin 26 → ℚ := ![0, 1/10, 0, 1/50, 0, 0, 3/25, 0, 0, 0, 0, 0, 0, 7/50, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0, 0]
private def colourknot3 : Fin 26 → Fin 6 := ![0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 1, 0, 0, 0, 0]
private def hknot3 : Fin 6 → ℚ := ![0, 293/243, 1009/918, 41/54, 293/243, 7/60]
private def yknot3 : Fin 6 → Fin 6 → ℚ :=
  ![![277/9, -223/9, 0, -5, 232/27, -3], ![10, 4574/243, 3664/243, -5, -910/243, -1969/243], ![10, 5324/459, 5783/459, -383/54, -367/153, -3395/459], ![10, 35/3, 115/27, 49/54, -77/27, 1/27], ![10, 18, 3664/243, -5, -910/243, -1969/243], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem knot3 : sharedAt (-340/27) (11/9) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-340/27))) (castVec sharedW)
      (((11/9) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-340/27)) sharedW (11/9) xknot3 uknot3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-340/27)) sharedW (11/9) colourknot3
        hknot3 yknot3 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot4 : Fin 6 → ℚ := ![10, 193/17, 210/17, -5, -69/34, -109/17]
private def uknot4 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 3/34, 0, 0, 0, 2/17, 0, 0, 3/34, 0, 0, 0, 1/34]
private def colourknot4 : Fin 26 → Fin 5 := ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 4]
private def hknot4 : Fin 5 → ℚ := ![0, 20/27, 7/60, 20/27, 47/72]
private def yknot4 : Fin 5 → Fin 6 → ℚ :=
  ![![10, 46/3, 0, -1/6, -19/6, -3], ![10, 271/18, 382/27, -5, -76/27, -425/54], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 18, 382/27, -5, -76/27, -425/54], ![965/72, 313/72, 593/72, -5, -1/36, -101/18]]

theorem knot4 : sharedAt (-21/2) (29/34) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-21/2))) (castVec sharedW)
      (((29/34) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-21/2)) sharedW (29/34) xknot4 uknot4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-21/2)) sharedW (29/34) colourknot4
        hknot4 yknot4 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot5 : Fin 6 → ℚ := ![10, 32/3, 32/3, 5/6, -1, -11/3]
private def uknot5 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 3/34, 0, 0, 0, 2/17, 0, 0, 3/34, 0, 0, 0, 1/34]
private def colourknot5 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 2, 0, 0, 3, 0, 0, 0, 4]
private def hknot5 : Fin 5 → ℚ := ![0, 1/30, 7/60, 1/30, 0]
private def yknot5 : Fin 5 → Fin 6 → ℚ :=
  ![![74/9, 29/3, 79/9, 0, -11/9, -3], ![10, 35/3, 184/15, 1/30, -19/15, -24/5], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 208/15, 63/5, -3/10, -19/15, -77/15], ![10, 2, 8/3, -2, 2/3, -3]]

theorem knot5 : sharedAt (-14/3) (1/6) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-14/3))) (castVec sharedW)
      (((1/6) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-14/3)) sharedW (1/6) xknot5 uknot5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-14/3)) sharedW (1/6) colourknot5
        hknot5 yknot5 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot6 : Fin 6 → ℚ := ![10, 35/3, 169/15, 107/60, -11/10, -52/15]
private def uknot6 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/20, 1/20, 0, 1/15, 0, 0, 0, 0, 1/20, 0, 1/15, 1/20, 0]
private def colourknot6 : Fin 26 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 0, 0, 3, 0, 4, 5, 0]
private def hknot6 : Fin 6 → ℚ := ![0, 7/75, 49/510, 7/75, 49/510, 0]
private def yknot6 : Fin 6 → Fin 6 → ℚ :=
  ![![25/3, 10, 26/3, 0, -4/3, -3], ![10, 35/3, 866/75, 97/75, -86/75, -96/25], ![10, 2702/255, 2621/255, 43/30, -76/85, -863/255], ![10, 1022/75, 312/25, 9/25, -86/75, -358/75], ![10, 2702/255, 2957/255, 43/30, -76/85, -863/255], ![10, 14, 38/3, 4, -4/3, -3]]

theorem knot6 : sharedAt (-61/15) (7/60) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-61/15))) (castVec sharedW)
      (((7/60) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-61/15)) sharedW (7/60) xknot6 uknot6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-61/15)) sharedW (7/60) colourknot6
        hknot6 yknot6 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot7 : Fin 6 → ℚ := ![10, 35/3, 169/15, 107/60, -11/10, -52/15]
private def uknot7 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/10, 0, 0, 1/10, 0, 0, 0, 1/10, 1/10, 0]
private def colourknot7 : Fin 26 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0]
private def hknot7 : Fin 4 → ℚ := ![0, 0, 7/102, 7/72]
private def yknot7 : Fin 4 → Fin 6 → ℚ :=
  ![![0, 0, -8, 0, 4, 0], ![10, 35/3, 31/3, 5/3, -4/3, -3], ![10, 539/51, 590/51, 5/3, -29/34, -167/51], ![10, 217/18, 23/2, 155/72, -41/36, -61/18]]

theorem knot7 : sharedAt (-23/6) (7/60) 4 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-23/6))) (castVec sharedW)
      (((7/60) : ℚ) : ℝ) 4 :=
    checkedExact sharedRows (sharedB (-23/6)) sharedW (7/60) xknot7 uknot7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-23/6)) sharedW (7/60) colourknot7
        hknot7 yknot7 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xknot12 : Fin 6 → ℚ := ![-10, 38/5, 20, 5, 7, -9]
private def uknot12 : Fin 26 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def colourknot12 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
private def hknot12 : Fin 5 → ℚ := ![0, 937/110, 1902/175, 163/20, 7/60]
private def yknot12 : Fin 5 → Fin 6 → ℚ :=
  ![![-804/5, 0, 0, 5, -313/5, -9], ![-10, 553/55, 20, 2977/110, 358/55, 9], ![-10, -18, 2161/175, 5, 303/25, 89/175], ![-10, 38/5, 20, 5, 7, -249/20], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem knot12 : sharedAt (263/5) (58/5) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (263/5))) (castVec sharedW)
      (((58/5) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (263/5)) sharedW (58/5) xknot12 uknot12
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (263/5)) sharedW (58/5) colourknot12
        hknot12 yknot12 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

end
end IntervalCertificates.Axis
