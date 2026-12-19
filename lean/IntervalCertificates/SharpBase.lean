import IntervalCertificates.SharedCells

/- A formal robustness supplement for the specific 26-row case.
   e j translates observation centre j, with zero-based indexing.
   All boxes contain real perturbations and keep the twelve hard rows fixed. -/
namespace IntervalCertificates.Room
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

abbrev E := Fin 7 → ℝ
def rhs (e : E) : Fin 26 → ℝ :=
  ![10,10,18,18,20,20,5,5,7,7,9,9,
    -4-e 0,4+e 0,-e 1,e 1,-4-e 2,4+e 2,17-e 3,-17+e 3,
    -3-e 4,3+e 4,-e 5,e 5,-4-e 6,4+e 6]
def val (e : E) : ℝ := (47+2*e 0-e 1-3*e 3+e 4)/17
def X (e : E) := (-234-19*e 0-33*e 1+54*e 3+50*e 4)/17
def U (e : E) := (62+3*e 0+7*e 1-13*e 3-7*e 4)/17
def V (e : E) := (137+8*e 0+13*e 1-12*e 3-13*e 4)/17
def Y (e : E) := (14+e 2+e 5-U e-4*V e)/2
def point (e : E) : Fin 6 → ℝ := ![-10,X e,Y e,5,U e,V e]
def good (e : E) (n : ℕ) := exactSize (realRows sharedRows) (rhs e)
  (castVec sharedW) (val e) n
def safe (e : E) := Feasible (realRows sharedRows) (rhs e)
  (castVec sharedW) (val e) (point e)
def tube (e : E) : Prop :=
  |e 0| ≤ 1/2 ∧ |e 1| ≤ 1/4 ∧ |e 2| ≤ 1/4 ∧ |e 3| ≤ 3/5 ∧
  |e 4| ≤ 1/4 ∧ |e 5| ≤ 1/4 ∧ |e 6| ≤ 1/4 ∧
  V e ≤ 9 ∧ 0 ≤ -4 - e 2 + e 5 + 6*val e - 3*U e ∧
  0 ≤ 1 + e 0 + e 1 - 2*e 3 - e 4 - e 6

def vec (a b c d f g h : ℝ) : E := ![a,b,c,d,f,g,h]
@[simp] theorem vec0 (a b c d f g h : ℝ) : vec a b c d f g h 0 = a := rfl
@[simp] theorem vec1 (a b c d f g h : ℝ) : vec a b c d f g h 1 = b := rfl
@[simp] theorem vec2 (a b c d f g h : ℝ) : vec a b c d f g h 2 = c := rfl
@[simp] theorem vec3 (a b c d f g h : ℝ) : vec a b c d f g h 3 = d := rfl
@[simp] theorem vec4 (a b c d f g h : ℝ) : vec a b c d f g h 4 = f := rfl
@[simp] theorem vec5 (a b c d f g h : ℝ) : vec a b c d f g h 5 = g := rfl
@[simp] theorem vec6 (a b c d f g h : ℝ) : vec a b c d f g h 6 = h := rfl

theorem tubeSafe (e : E) (he : tube e) : safe e := by
  simp only [tube, abs_le] at he
  rcases he with ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨f,F⟩,⟨g,G⟩,⟨h,H⟩,vmax,near,q⟩
  unfold V at vmax
  simp only [val,U] at near
  constructor
  · unfold val; linarith
  intro i
  fin_cases i <;>
    norm_num [realRows,castVec,sharedRows,sharedW,point,rhs,dot,Fin.sum_univ_succ,X,Y,U,V,val] <;>
    linarith

theorem rhsMix (e f : E) (p : ℝ) : mix p (rhs e) (rhs f) = rhs (mix p e f) := by
  funext i
  fin_cases i <;> norm_num [rhs,mix] <;> ring

theorem transfer {e f : E} (he : safe e) (hf : safe f)
    {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    {n : ℕ} (h : good (mix a e f) n) : good (mix b e f) n := by
  have affine (t : ℝ) : (1-t)*val e + t*val f = val (mix t e f) := by
    simp only [val,mix]; ring
  unfold good at *
  rw [← rhsMix,← affine] at h ⊢
  exact chordSize he hf ha ha' hb hb' h

theorem axisEq (t : ℝ) :
    rhs (vec 0 0 0 t 0 0 0) = sharedRhs (20-t) := by
  funext i
  fin_cases i <;> simp +decide [rhs,sharedRhs,sharedB] <;> ring

theorem centre : good 0 6 := by
  have z : (0:E) = (vec 0 0 0 0 0 0 0) := by funext i; fin_cases i <;> rfl
  rw [good,z,axisEq]
  norm_num [val]
  exact sharedAnchor20

theorem openSegment (e : E) (left : safe (-e)) (right : safe e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) : good (fun i => t*e i) 6 := by
  have a : mix (1/2:ℝ) (-e) e = 0 := by
    funext i; simp [mix]; ring
  have b : mix ((1+t)/2) (-e) e = (fun i => t*e i) := by
    funext i; simp [mix]; ring
  rw [← b]
  exact transfer left right (a:=1/2) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by rw [a]; exact centre)
theorem axisFive : good (vec 0 0 0 (1/2) 0 0 0) 5 := by
  rw [good,axisEq]
  norm_num [val]
  exact sharedAnchorK4

end
end IntervalCertificates.Room
