import IntervalCertificates.Shared

/-! Exact values at all knots and one interior point per segment.
The third segment uses the separate 47/17 witness. -/
namespace IntervalCertificates
open Finset
open scoped Classical

def sharePointK0 : Fin 6 → ℚ := ![53/6, 19/2, 55/6, 5, -1/3, -1]
def shareDualK0 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/10, 0, 0, 1/10, 0, 0, 0, 1/10, 1/10, 0]
def shareGroupK0 : Fin 26 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0]
def shareLevelK0 : Fin 4 → ℚ := ![13/34, 7/60, 13/34, 2/9]
def shareDropK0 : Fin 4 → Fin 6 → ℚ :=
  ![![19/2, 327/34, 243/34, 5, -3/17, -25/17], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![19/2, 327/34, 361/34, 5, -3/17, -25/17], ![61/9, 137/9, 109/9, 5, -16/9, -19/9]]
theorem shareAcceptK0 :
    checkQ sharedRows (sharedB (0)) sharedW (1/2) sharePointK0 shareDualK0 = true := by
  decide +kernel

theorem shareLowerK0 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (0))) (castVec sharedW)
      ((1/2 : ℚ) : ℝ) u) : 4 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (0)) sharedW (1/2) shareGroupK0
    shareLevelK0 shareDropK0 (by decide +kernel) u du

theorem shareExactK0 :
    exactSize (realRows sharedRows) (castVec (sharedB (0))) (castVec sharedW)
      ((1/2 : ℚ) : ℝ) 4 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK0 (by decide +kernel)
    (by decide +kernel) shareLowerK0

def sharePointK1 : Fin 6 → ℚ := ![35/6, 35/6, 37/6, 5, 1/3, 1/3]
def shareDualK1 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/10, 0, 0, 1/10, 0, 0, 0, 1/10, 1/10, 0]
def shareGroupK1 : Fin 26 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0]
def shareLevelK1 : Fin 4 → ℚ := ![79/102, 7/60, 79/102, 1/2]
def shareDropK1 : Fin 4 → Fin 6 → ℚ :=
  ![![37/6, 601/102, 169/102, 5, 7/17, 5/51], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![37/6, 601/102, 703/102, 5, 7/17, 5/51], ![3/2, 31/2, 61/6, 5, -7/3, -1]]
theorem shareAcceptK1 :
    checkQ sharedRows (sharedB (10/3)) sharedW (5/6) sharePointK1 shareDualK1 = true := by
  decide +kernel

theorem shareLowerK1 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (10/3))) (castVec sharedW)
      ((5/6 : ℚ) : ℝ) u) : 4 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (10/3)) sharedW (5/6) shareGroupK1
    shareLevelK1 shareDropK1 (by decide +kernel) u du

theorem shareExactK1 :
    exactSize (realRows sharedRows) (castVec (sharedB (10/3))) (castVec sharedW)
      ((5/6 : ℚ) : ℝ) 4 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK1 (by decide +kernel)
    (by decide +kernel) shareLowerK1

def sharePointK2 : Fin 6 → ℚ := ![17/6, 13/6, 19/6, 5, 1, 5/3]
def shareDualK2 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/10, 0, 0, 1/10, 0, 0, 0, 1/10, 1/10, 0]
def shareGroupK2 : Fin 26 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0]
def shareLevelK2 : Fin 4 → ℚ := ![0, 7/60, 1/6, 7/9]
def shareDropK2 : Fin 4 → Fin 6 → ℚ :=
  ![![55/9, 0, 23/9, 5/3, 23/9, -3], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![-17/6, -49/6, -43/6, 5, 7/3, 9], ![-34/9, 142/9, 74/9, 5, -26/9, 1/9]]
theorem shareAcceptK2 :
    checkQ sharedRows (sharedB (20/3)) sharedW (7/6) sharePointK2 shareDualK2 = true := by
  decide +kernel

theorem shareLowerK2 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (20/3))) (castVec sharedW)
      ((7/6 : ℚ) : ℝ) u) : 4 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (20/3)) sharedW (7/6) shareGroupK2
    shareLevelK2 shareDropK2 (by decide +kernel) u du

theorem shareExactK2 :
    exactSize (realRows sharedRows) (castVec (sharedB (20/3))) (castVec sharedW)
      ((7/6 : ℚ) : ℝ) 4 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK2 (by decide +kernel)
    (by decide +kernel) shareLowerK2

def sharePointK3 : Fin 6 → ℚ := ![-43/12, -1021/204, -817/204, 5, 145/68, 239/51]
def shareDualK3 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 0, 0, 3/34, 0, 0, 0, 2/17, 3/34, 0, 0, 0, 1/34, 0]
def shareGroupK3 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 4, 0]
def shareLevelK3 : Fin 5 → ℚ := ![217/120, 217/120, 7/60, 217/120, 105/68]
def shareDropK3 : Fin 5 → Fin 6 → ℚ :=
  ![![-353/120, -587/120, -313/120, 5, 137/60, 127/30], ![-169/40, -307/120, -207/40, 5, 137/60, 331/60], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![-169/40, -179/24, -207/40, 5, 137/60, 331/60], ![-10, 279/34, -551/204, 5, -335/204, 54/17]]
theorem shareAcceptK3 :
    checkQ sharedRows (sharedB (157/12)) sharedW (98/51) sharePointK3 shareDualK3 = true := by
  decide +kernel

theorem shareLowerK3 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (157/12))) (castVec sharedW)
      ((98/51 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (157/12)) sharedW (98/51) shareGroupK3
    shareLevelK3 shareDropK3 (by decide +kernel) u du

theorem shareExactK3 :
    exactSize (realRows sharedRows) (castVec (sharedB (157/12))) (castVec sharedW)
      ((98/51 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK3 (by decide +kernel)
    (by decide +kernel) shareLowerK3

def sharePointK4 : Fin 6 → ℚ := ![-10, -207/17, -190/17, 5, 111/34, 131/17]
def shareDualK4 : Fin 26 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/34, 0, 0, 3/34, 0, 0, 0, 2/17, 3/34, 0, 0, 0, 1/34, 0]
def shareGroupK4 : Fin 26 → Fin 5 := ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 4, 0]
def shareLevelK4 : Fin 5 → ℚ := ![49/20, 70/27, 7/60, 70/27, 133/72]
def shareDropK4 : Fin 5 → Fin 6 → ℚ :=
  ![![-35/12, -5/4, 793/60, -5, 107/30, -9], ![-10, -527/54, -338/27, 5, 104/27, 475/54], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![-10, -442/27, -338/27, 5, 104/27, 475/54], ![-1735/72, 1213/72, 53/72, 5, -181/36, 79/18]]
theorem shareAcceptK4 :
    checkQ sharedRows (sharedB (39/2)) sharedW (91/34) sharePointK4 shareDualK4 = true := by
  decide +kernel

theorem shareLowerK4 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (39/2))) (castVec sharedW)
      ((91/34 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (39/2)) sharedW (91/34) shareGroupK4
    shareLevelK4 shareDropK4 (by decide +kernel) u du

theorem shareExactK4 :
    exactSize (realRows sharedRows) (castVec (sharedB (39/2))) (castVec sharedW)
      ((91/34 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK4 (by decide +kernel)
    (by decide +kernel) shareLowerK4

def sharePointK6 : Fin 6 → ℚ := ![-10, -18, -40/3, 5, 14/3, 9]
def shareDualK6 : Fin 26 → ℚ := ![1/13, 0, 0, 0, 0, 0, 0, 1/13, 0, 0, 0, 1/13, 2/13, 0, 0, 0, 0, 0, 0, 3/13, 0, 0, 0, 0, 0, 0]
def shareGroupK6 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 2, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0]
def shareLevelK6 : Fin 5 → ℚ := ![295/102, 295/102, 367/129, 79/30, 7/60]
def shareDropK6 : Fin 5 → Fin 6 → ℚ :=
  ![![-71/6, -1451/102, -1349/102, 5, 61/17, 437/51], ![10, 388/51, 439/51, 161/6, 61/17, 437/51], ![-10, -2248/129, -20, 5, 742/129, 1421/129], ![-23/6, -13/6, 391/30, -5, 59/15, -9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]
theorem shareAcceptK6 :
    checkQ sharedRows (sharedB (64/3)) sharedW (3) sharePointK6 shareDualK6 = true := by
  decide +kernel

theorem shareLowerK6 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (64/3))) (castVec sharedW)
      ((3 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (64/3)) sharedW (3) shareGroupK6
    shareLevelK6 shareDropK6 (by decide +kernel) u du

theorem shareExactK6 :
    exactSize (realRows sharedRows) (castVec (sharedB (64/3))) (castVec sharedW)
      ((3 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK6 (by decide +kernel)
    (by decide +kernel) shareLowerK6

def sharePointK7 : Fin 6 → ℚ := ![-10, -18, -167/12, 5, 35/6, 137/16]
def shareDualK7 : Fin 26 → ℚ := ![1/10, 0, 1/50, 0, 0, 0, 0, 3/25, 0, 0, 0, 0, 7/50, 0, 0, 1/50, 0, 0, 0, 6/25, 0, 0, 0, 0, 0, 0]
def shareGroupK7 : Fin 26 → Fin 6 := ![0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]
def shareLevelK7 : Fin 6 → ℚ := ![923/264, 799/208, 923/264, 1439/480, 799/208, 7/60]
def shareDropK7 : Fin 6 → Fin 6 → ℚ :=
  ![![-7649/528, -2553/176, -8179/528, 5, 2111/528, 9], ![-10, -2047/104, -2255/156, 5, 3787/624, 9], ![10, 2111/264, 2375/264, 15569/528, 2111/528, 9], ![-181/32, -383/96, 2027/160, -5, 373/80, -9], ![-10, -799/52, -2255/156, 5, 3787/624, 9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]
theorem shareAcceptK7 :
    checkQ sharedRows (sharedB (1199/48)) sharedW (31/8) sharePointK7 shareDualK7 = true := by
  decide +kernel

theorem shareLowerK7 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (1199/48))) (castVec sharedW)
      ((31/8 : ℚ) : ℝ) u) : 6 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (1199/48)) sharedW (31/8) shareGroupK7
    shareLevelK7 shareDropK7 (by decide +kernel) u du

theorem shareExactK7 :
    exactSize (realRows sharedRows) (castVec (sharedB (1199/48))) (castVec sharedW)
      ((31/8 : ℚ) : ℝ) 6 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK7 (by decide +kernel)
    (by decide +kernel) shareLowerK7

def sharePointK8 : Fin 6 → ℚ := ![-10, -18, -29/2, 5, 7, 65/8]
def shareDualK8 : Fin 26 → ℚ := ![1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0]
def shareGroupK8 : Fin 26 → Fin 5 := ![0, 0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
def shareLevelK8 : Fin 5 → ℚ := ![183/44, 183/44, 487/104, 269/80, 7/60]
def shareDropK8 : Fin 5 → Fin 6 → ℚ :=
  ![![-1479/88, -1189/88, -1509/88, 5, 381/88, 9], ![10, 381/44, 425/44, 2799/88, 381/88, 9], ![-10, -1111/52, -405/26, 5, 777/104, 9], ![13/60, -581/120, 20, 647/240, 647/120, -9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]
theorem shareAcceptK8 :
    checkQ sharedRows (sharedB (229/8)) sharedW (19/4) sharePointK8 shareDualK8 = true := by
  decide +kernel

theorem shareLowerK8 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (229/8))) (castVec sharedW)
      ((19/4 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (229/8)) sharedW (19/4) shareGroupK8
    shareLevelK8 shareDropK8 (by decide +kernel) u du

theorem shareExactK8 :
    exactSize (realRows sharedRows) (castVec (sharedB (229/8))) (castVec sharedW)
      ((19/4 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK8 (by decide +kernel)
    (by decide +kernel) shareLowerK8

def sharePointK9 : Fin 6 → ℚ := ![-10, -123/7, -403/28, 5, 7, 895/112]
def shareDualK9 : Fin 26 → ℚ := ![1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0]
def shareGroupK9 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
def shareLevelK9 : Fin 5 → ℚ := ![369/88, 369/88, 959/200, 541/160, 7/60]
def shareDropK9 : Fin 5 → Fin 6 → ℚ :=
  ![![-2979/176, -2369/176, -3033/176, 5, 765/176, 9], ![10, 765/88, 853/88, 5619/176, 765/176, 9], ![-10, -18, -1453/100, 5, 353/50, 3241/400], ![17/120, -1189/240, 20, 1303/480, 1303/240, -9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]
theorem shareAcceptK9 :
    checkQ sharedRows (sharedB (461/16)) sharedW (269/56) sharePointK9 shareDualK9 = true := by
  decide +kernel

theorem shareLowerK9 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (461/16))) (castVec sharedW)
      ((269/56 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (461/16)) sharedW (269/56) shareGroupK9
    shareLevelK9 shareDropK9 (by decide +kernel) u du

theorem shareExactK9 :
    exactSize (realRows sharedRows) (castVec (sharedB (461/16))) (castVec sharedW)
      ((269/56 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK9 (by decide +kernel)
    (by decide +kernel) shareLowerK9

def sharePointK10 : Fin 6 → ℚ := ![-10, -120/7, -100/7, 5, 7, 55/7]
def shareDualK10 : Fin 26 → ℚ := ![1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 1/7, 0, 0, 1/7, 0, 0, 0, 0, 0, 0, 2/7, 0, 0, 0, 0, 0, 0]
def shareGroupK10 : Fin 26 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
def shareLevelK10 : Fin 5 → ℚ := ![93/22, 93/22, 121/25, 17/5, 7/60]
def shareDropK10 : Fin 5 → Fin 6 → ℚ :=
  ![![-375/22, -295/22, -381/22, 5, 48/11, 9], ![10, 96/11, 107/11, 705/22, 48/11, 9], ![-10, -18, -364/25, 5, 178/25, 202/25], ![1/15, -76/15, 20, 41/15, 82/15, -9], ![10, 35/3, 169/15, 107/60, -11/10, -52/15]]
theorem shareAcceptK10 :
    checkQ sharedRows (sharedB (29)) sharedW (34/7) sharePointK10 shareDualK10 = true := by
  decide +kernel

theorem shareLowerK10 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (29))) (castVec sharedW)
      ((34/7 : ℚ) : ℝ) u) : 5 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (29)) sharedW (34/7) shareGroupK10
    shareLevelK10 shareDropK10 (by decide +kernel) u du

theorem shareExactK10 :
    exactSize (realRows sharedRows) (castVec (sharedB (29))) (castVec sharedW)
      ((34/7 : ℚ) : ℝ) 5 := by
  exact checkedExact _ _ _ _ _ _ shareAcceptK10 (by decide +kernel)
    (by decide +kernel) shareLowerK10

end IntervalCertificates
