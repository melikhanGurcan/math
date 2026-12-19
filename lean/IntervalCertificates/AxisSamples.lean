import IntervalCertificates.SharedCells

/- Exact rational witnesses for the missing knots and interior samples.
   Each colour has its own feasible point at a strictly smaller radius
   after all rows of that colour are removed. -/
namespace IntervalCertificates.Axis
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private def xsample1 : Fin 6 → ℚ := ![10, 18, 64/7, -5, -7, 18/7]
private def usample1 : Fin 26 → ℚ := ![0, 1/7, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0, 0]
private def coloursample1 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
private def hsample1 : Fin 5 → ℚ := ![0, 113/22, 251/35, 7/2, 7/60]
private def ysample1 : Fin 5 → Fin 6 → ℚ :=
  ![![104, 0, 0, -5, 35, 0], ![10, 92/11, 103/11, -511/22, -53/11, -9], ![10, 18, 464/35, -5, -44/5, -27/35], ![10, 27/2, -21/2, -5, -7, 13/2], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem sample1 : sharedAt (-36) (52/7) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-36))) (castVec sharedW)
      (((52/7) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-36)) sharedW (52/7) xsample1 usample1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-36)) sharedW (52/7) coloursample1
        hsample1 ysample1 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample2 : Fin 6 → ℚ := ![10, 18, 1562/105, -5, -179/30, -197/35]
private def usample2 : Fin 26 → ℚ := ![0, 4/35, 0, 1/35, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 9/35, 0, 1/35, 0, 0, 0, 0, 0]
private def coloursample2 : Fin 26 → Fin 6 := ![0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0]
private def hsample2 : Fin 6 → ℚ := ![0, 71/21, 169/66, 101/60, 7/60, 86/25]
private def ysample2 : Fin 6 → Fin 6 → ℚ :=
  ![![123/2, 18, 0, -5, 125/6, 0], ![10, 139/6, 362/21, -5, -7, -317/42], ![10, 361/33, 394/33, -469/33, -233/66, -9], ![10, 35/3, -47/15, -1/60, -47/10, 56/15], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 18, 1222/75, -5, -494/75, -339/50]]

theorem sample2 : sharedAt (-131/6) (247/70) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-131/6))) (castVec sharedW)
      (((247/70) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-131/6)) sharedW (247/70) xsample2 usample2
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-131/6)) sharedW (247/70) coloursample2
        hsample2 ysample2 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample3 : Fin 6 → ℚ := ![10, 18, 2044/135, -5, -578/135, -344/45]
private def usample3 : Fin 26 → ℚ := ![0, 1/10, 0, 1/50, 0, 0, 3/25, 0, 0, 0, 0, 0, 0, 7/50, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0, 0]
private def coloursample3 : Fin 26 → Fin 6 := ![0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]
private def hsample3 : Fin 6 → ℚ := ![0, 403/243, 1229/918, 26/27, 176/105, 7/60]
private def ysample3 : Fin 6 → Fin 6 → ℚ :=
  ![![359/9, 18, 0, -5, 368/27, 0], ![10, 5014/243, 3884/243, -5, -1130/243, -2024/243], ![10, 5434/459, 5893/459, -493/54, -422/153, -3835/459], ![10, 35/3, 71/27, 19/27, -88/27, 23/27], ![10, 18, 14836/945, -5, -611/135, -2551/315], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]

theorem sample3 : sharedAt (-395/27) (77/45) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-395/27))) (castVec sharedW)
      (((77/45) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-395/27)) sharedW (77/45) xsample3 usample3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-395/27)) sharedW (77/45) coloursample3
        hsample3 ysample3 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample4 : Fin 6 → ℚ := ![10, 499/34, 6235/459, -5, -5195/1836, -1094/153]
private def usample4 : Fin 26 → ℚ := ![0, 1/17, 0, 0, 0, 0, 1/17, 0, 0, 0, 0, 0, 0, 2/17, 1/17, 0, 0, 0, 3/17, 0, 0, 1/17, 0, 0, 0, 0]
private def coloursample4 : Fin 26 → Fin 6 := ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 4, 0, 0, 5, 0, 0, 0, 0]
private def hsample4 : Fin 6 → ℚ := ![0, 448/459, 707/1080, 473/486, 7/60, 473/486]
private def ysample4 : Fin 6 → Fin 6 → ℚ :=
  ![![995/36, -779/36, 0, -5, 815/108, -3], ![10, 10535/918, 11453/918, -653/108, -1355/612, -3169/459], ![10, 35/3, 688/135, 1093/1080, -1427/540, -103/270], ![10, 5443/324, 3551/243, -5, -797/243, -7763/972], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 18, 3551/243, -5, -797/243, -7763/972]]

theorem sample4 : sharedAt (-1247/108) (635/612) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-1247/108))) (castVec sharedW)
      (((635/612) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-1247/108)) sharedW (635/612) xsample4 usample4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-1247/108)) sharedW (635/612) coloursample4
        hsample4 ysample4 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample5 : Fin 6 → ℚ := ![10, 1123/102, 1225/102, -25/12, -103/68, -257/51]
private def usample5 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 3/34, 0, 0, 0, 2/17, 0, 0, 3/34, 0, 0, 0, 1/34]
private def coloursample5 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 4]
private def hsample5 : Fin 5 → ℚ := ![0, 31/120, 7/60, 31/120, 59/144]
private def ysample5 : Fin 5 → Fin 6 → ℚ :=
  ![![331/36, 151/12, 0, 0, -79/36, -3], ![10, 731/60, 791/60, -421/120, -37/20, -413/60], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 199/12, 791/60, -421/120, -37/20, -413/60], ![10, 209/36, 31/4, -545/144, -37/72, -167/36]]

theorem sample5 : sharedAt (-91/12) (26/51) 5 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-91/12))) (castVec sharedW)
      (((26/51) : ℚ) : ℝ) 5 :=
    checkedExact sharedRows (sharedB (-91/12)) sharedW (26/51) xsample5 usample5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-91/12)) sharedW (26/51) coloursample5
        hsample5 ysample5 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample6 : Fin 6 → ℚ := ![10, 67/6, 329/30, 157/120, -21/20, -107/30]
private def usample6 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/12, 1/12, 0, 1/36, 0, 1/12, 0, 0, 1/12, 0, 1/36, 0, 0]
private def coloursample6 : Fin 26 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 5, 0, 0]
private def hsample6 : Fin 6 → ℚ := ![0, 19/300, 67/510, 7/60, 19/300, 67/510]
private def ysample6 : Fin 6 → Fin 6 → ℚ :=
  ![![77/10, 10, 26/3, 0, -4/3, -3], ![10, 35/3, 893/75, 199/300, -181/150, -108/25], ![10, 2711/255, 5341/510, 17/15, -161/170, -899/255], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![10, 1031/75, 627/50, 3/100, -181/150, -743/150], ![10, 2711/255, 2966/255, 17/15, -161/170, -899/255]]

theorem sample6 : sharedAt (-131/30) (17/120) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-131/30))) (castVec sharedW)
      (((17/120) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-131/30)) sharedW (17/120) xsample6 usample6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-131/30)) sharedW (17/120) coloursample6
        hsample6 ysample6 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

private def xsample7 : Fin 6 → ℚ := ![10, 35/3, 169/15, 107/60, -11/10, -52/15]
private def usample7 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/20, 1/20, 0, 1/15, 0, 0, 0, 0, 1/20, 0, 1/15, 1/20, 0]
private def coloursample7 : Fin 26 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 3, 0, 4, 5, 0]
private def hsample7 : Fin 6 → ℚ := ![0, 21/200, 7/85, 21/200, 7/85, 77/720]
private def ysample7 : Fin 6 → Fin 6 → ℚ :=
  ![![25/3, 10, 26/3, 0, -4/3, -3], ![10, 35/3, 1711/150, 923/600, -337/300, -274/75], ![10, 1799/170, 3469/340, 31/20, -297/340, -283/85], ![10, 679/50, 3737/300, 293/600, -337/300, -1411/300], ![10, 1799/170, 1969/170, 31/20, -297/340, -283/85], ![10, 427/36, 683/60, 1417/720, -403/360, -617/180]]

theorem sample7 : sharedAt (-79/20) (7/60) 6 := by
  have h : exactSize (realRows sharedRows) (castVec (sharedB (-79/20))) (castVec sharedW)
      (((7/60) : ℚ) : ℝ) 6 :=
    checkedExact sharedRows (sharedB (-79/20)) sharedW (7/60) xsample7 usample7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (checkDropsSound sharedRows (sharedB (-79/20)) sharedW (7/60) coloursample7
        hsample7 ysample7 (by decide +kernel))
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
    Rat.cast_one, Rat.cast_neg] at h
  unfold sharedAt
  simpa only [neg_div] using h

end
end IntervalCertificates.Axis
