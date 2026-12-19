import IntervalCertificates.AllShortest

/-! Reconstruction on the full attaining face. The coordinates x, y, z
are the three mixture weights divided by 9, 7, 7 respectively. The other
four coordinates are cancellation amounts. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ} {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

structure Domain (r d a b l h : ℝ) : Prop where
  lo : 7/60 ≤ r
  hi : r ≤ 7/6
  hd : 0 < d
  ha : 0 ≤ a
  hb : 0 ≤ b
  hl : 0 ≤ l
  hh : 0 ≤ h
  lim : d ≤ center r 0 + 10

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  f : ℝ
  g : ℝ
  j : ℝ
  k : ℝ

def model (v : Point) : Fin 26 → ℝ :=
  ![v.f,0,0,0,0,0,v.x+3*v.y+v.z,0,0,0,0,0,0,0,0,0,0,v.z,v.y+v.z,
    0,0,0,0,v.x,2*v.x+2*v.y+v.z,0]

def upper (v : Point) : Fin 6 → ℝ :=
  ![v.g+v.f+2*v.x+3*v.y+2*v.z,0,v.j,0,0,v.k+3*v.y]

def lower (v : Point) : Fin 6 → ℝ :=
  ![v.g,0,v.j+v.x+v.z,0,0,v.k]

structure Mixture (v : Point) : Prop where
  nx : 0 ≤ v.x
  ny : 0 ≤ v.y
  nz : 0 ≤ v.z
  nf : 0 ≤ v.f
  ng : 0 ≤ v.g
  nj : 0 ≤ v.j
  nk : 0 ≤ v.k
  mass : 9*v.x+7*v.y+7*v.z = 1

structure Allowed (r d a b l h : ℝ) (v : Point) : Prop extends Mixture v where
  actX : v.x * (excess r d h - d/3) = 0
  actY : v.y * (excess r d h - (3*d-3*h-2*r)/7) = 0
  actZ : v.z * (excess r d h - (3*d-8*r)/7) = 0
  freeF : v.f * (center r 0 + 10 - d) = 0
  freeG : v.g * a = 0
  freeJ : v.j * b = 0
  freeK : v.k * (h+l) = 0

variable {v : Point}

/-- Reconstruction respects the original 26 model rows, the signs on
the added interval rows, the column constraints and the normalization. -/
theorem reconstruct (m : Mixture v) : normalized (model v) (upper v) (lower v) := by
  obtain ⟨x,y,z,f,g,j,k,mass⟩ := m
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [model] <;> linarith
  · constructor
    · intro i
      fin_cases i <;> norm_num [upper] <;> linarith
    · intro i hi
      fin_cases i <;> first | rfl | exact (hi (by unfold held; decide)).elim
  · constructor
    · intro i
      fin_cases i <;> norm_num [lower] <;> linarith
    · intro i hi
      fin_cases i <;> first | rfl | exact (hi (by unfold held; decide)).elim
  · norm_num [dot,model,Fin.sum_univ_succ,castVec,sharedW]
    linarith only [mass]
  · intro i
    fin_cases i <;> norm_num [columnSum,model,upper,lower,Fin.sum_univ_succ,
      realRows,castVec,sharedRows] <;> ring

private theorem modelZeros (v : Point) (i : Fin 26) (e₀ : i ≠ 0) (e₆ : i ≠ 6)
    (e₁₇ : i ≠ 17) (e₁₈ : i ≠ 18) (e₂₃ : i ≠ 23) (e₂₄ : i ≠ 24) :
    model v i = 0 := by
  fin_cases i <;> first | rfl | exact (e₀ rfl).elim | exact (e₆ rfl).elim |
    exact (e₁₇ rfl).elim | exact (e₁₈ rfl).elim | exact (e₂₃ rfl).elim | exact (e₂₄ rfl).elim

def attains (r d a b l h : ℝ) (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  normalized u p q ∧ displacedScore r d a b l h u p q = r + excess r d h

theorem fromPoint (ok : Allowed r d a b l h v) :
    attains r d a b l h (model v) (upper v) (lower v) := by
  have hn := reconstruct ok.toMixture
  refine ⟨hn,?_⟩
  rw [coneScore _ _ _ _ _ _ hn (modelZeros v)]
  change 9*v.x * _ + 7*(v.y+v.z-v.z)*_ + 7*v.z*_ -
    (v.f * _ + v.g*a + v.j*b + v.k*(h+l)) = _
  have eq := congrArg (fun c : ℝ => c*(r+excess r d h)) ok.mass
  dsimp only at eq
  linarith only [eq,ok.actX,ok.actY,ok.actZ,ok.freeF,ok.freeG,ok.freeJ,ok.freeK]

def coordinates (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Point :=
  ⟨u 23,u 18 - u 17,u 17,u 0,q 0,p 2,q 5⟩

theorem leftInverse (v : Point) :
    coordinates (model v) (upper v) (lower v) = v := by
  change Point.mk v.x (v.y+v.z-v.z) v.z v.f v.g v.j v.k = v
  rw [add_sub_cancel_right]

/-- The seven coordinates recover every attaining point, including all
four independent cancellation directions at zero cost. -/
theorem toPoint (hd : Domain r d a b l h) (w : attains r d a b l h u p q) :
    Allowed r d a b l h (coordinates u p q) ∧
    model (coordinates u p q) = u ∧ upper (coordinates u p q) = p ∧
    lower (coordinates u p q) = q := by
  obtain ⟨hn,he⟩ := w
  obtain ⟨hz,hs,tx,ty,tz,tf,tg,tj,tk⟩ :=
    (attainingIff hd.lo hd.hi hd.hd hd.ha hd.hb hd.hl hd.hh hd.lim hn).mp he
  obtain ⟨m,x,y,z,s,t⟩ := coneComponents hn hz
  have ny : 0 ≤ u 18-u 17 := by
    rcases hs with e|e
    · linarith only [hn.1 18,e]
    · linarith only [hn.2.1.1 5,t,e]
  refine ⟨⟨⟨hn.1 23,ny,hn.1 17,hn.1 0,hn.2.2.1.1 0,hn.2.1.1 2,hn.2.2.1.1 5,?_⟩,
    tx,ty,tz,tf,tg,tj,tk⟩,?_,?_,?_⟩
  · simp only [coordinates]
    linarith only [m]
  · funext i
    fin_cases i <;> first | rfl | (symm; apply hz <;> decide) | skip
    · change _ = u 6
      norm_num [coordinates,model]
      linarith only [x]
    · change _ = u 18
      norm_num [coordinates,model]
    change _ = u 24
    norm_num [coordinates,model]
    linarith only [y]
  · funext i
    fin_cases i <;> first | rfl | (symm; apply hn.2.1.2; unfold held; decide) | skip
    · change _ = p 0
      norm_num [coordinates,upper]
      linarith only [z]
    · change _ = p 5
      norm_num [coordinates,upper]
      linarith only [t]
  · funext i
    fin_cases i <;> first | rfl | (symm; apply hn.2.2.1.2; unfold held; decide) | skip
    change _ = q 2
    norm_num [coordinates,lower]
    exact s.symm

end
end IntervalCertificates.Axis.DelayBox.Count
