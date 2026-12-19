import IntervalCertificates.Sharp

/- Exact minimum support on the ENTIRE critical boxes, not only at witnesses.
   This statement also applies to a polytope containing all three boxes. -/
namespace IntervalCertificates.Room
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

def slack (e : E) : ℝ := 1 + e 0 + e 1 - 2*e 3 - e 4 - e 6
def band (e : E) : Prop :=
  |e 0| ≤ 2/5 ∧ |e 1| ≤ 11/50 ∧ |e 2| ≤ 11/50 ∧ |e 3| ≤ 1/2 ∧
  |e 4| ≤ 11/50 ∧ |e 5| ≤ 11/50 ∧ |e 6| ≤ 11/50 ∧
  V e ≤ 43/5 ∧ 1/3 ≤ -4 - e 2 + e 5 + 6*val e - 3*U e ∧ 0 ≤ slack e

theorem boxes {e : E} (h : cover flat e ∨ cover weighted e ∨ cover axis e) :
    band e := by
  rcases h with h|h|h <;> (
    have a := abs_le.mp (h 0)
    have b := abs_le.mp (h 1)
    have c := abs_le.mp (h 2)
    have d := abs_le.mp (h 3)
    have f := abs_le.mp (h 4)
    have g := abs_le.mp (h 5)
    have j := abs_le.mp (h 6)
    simp [flat,weighted,axis] at a b c d f g j
    simp only [band, abs_le, U,V,val,slack]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try constructor) <;> linarith)

theorem zeroFace (e : E) (h : band e) (hz : slack e = 0) : good e 5 := by
  simp only [band, abs_le, U,V,val,slack] at h
  rcases h with ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨f,F⟩,⟨g,G⟩,⟨j,J⟩,vm,near,q⟩
  unfold slack at hz
  apply fiveOnFace <;>
    simp only [tube,abs_le,mix,axis,U,V,val,vec0,vec1,vec2,vec3,vec4,vec5,vec6] <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try constructor) <;> linarith

theorem dilate (e : E) (h : band e) (p : ℝ) (hp : 1 ≤ p) (hq : p ≤ 11/10)
    (hz : 0 ≤ slack (fun i => p*e i)) : tube (fun i => p*e i) := by
  simp only [band, abs_le, U,V,val,slack] at h
  rcases h with ⟨a,b,c,d,f,g,j,vm,near,q⟩
  have hn : 0 ≤ p := by linarith
  have scale (i : Fin 7) (k : ℝ) (u : -k ≤ e i ∧ e i ≤ k) :
      -(p*k) ≤ p*e i ∧ p*e i ≤ p*k := by
    constructor
    · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left u.1 hn
    · exact mul_le_mul_of_nonneg_left u.2 hn
  have a' := scale 0 _ a
  have b' := scale 1 _ b
  have c' := scale 2 _ c
  have d' := scale 3 _ d
  have f' := scale 4 _ f
  have g' := scale 5 _ g
  have j' := scale 6 _ j
  have vm' := mul_le_mul_of_nonneg_left vm hn
  have near' := mul_le_mul_of_nonneg_left near hn
  simp only [tube,abs_le,U,V,val]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,hz⟩ <;> (try constructor) <;> linarith

theorem positiveFace (e : E) (h : band e) (hz : 0 < slack e) : good e 6 := by
  let s := min (1/10 : ℝ) (slack e)
  have lo : 0 < s := lt_min (by norm_num) hz
  have hi : s ≤ 1/10 := min_le_left _ _
  have gap : s ≤ slack e := min_le_right _ _
  let p := 1+s
  have hp : 1 < p := by dsimp [p]; linarith
  have hn : 0 < p := by linarith
  have hq : p ≤ 11/10 := by dsimp [p]; linarith
  let z : E := fun i => p*e i
  have gz : 0 ≤ slack z := by
    have eq : slack z = p*slack e - s := by unfold slack z p; ring
    rw [eq]
    exact sub_nonneg.mpr (gap.trans (le_mul_of_one_le_left hz.le hp.le))
  have sz := tubeSafe z (dilate e h p hp.le hq gz)
  let y : E := fun i => -(1/10)*e i
  have sy : safe y := by
    apply tubeSafe
    simp only [band,abs_le,U,V,val,slack] at h
    rcases h with ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨f,F⟩,⟨g,G⟩,⟨j,J⟩,vm,near,q⟩
    simp only [tube,abs_le, U,V,val,y]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try constructor) <;> linarith
  have pos : 0 < 10*p+1 := by linarith
  have back : mix (11/(10*p+1)) y z = e := by
    funext i
    simp only [mix,y,z]
    calc
      _ = (11/(10*p+1)*(10*p+1) - 1) * e i / 10 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ pos.ne']; ring
  have forward : mix (1/(10*p+1)) y z = 0 := by
    funext i
    simp only [mix,y,z,Pi.zero_apply]
    calc
      _ = (1/(10*p+1)*(10*p+1) - 1) * e i / 10 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ pos.ne']; ring
  have h' := transfer (n:=6) sy sz (a:=1/(10*p+1)) (b:=11/(10*p+1))
    (div_pos (by norm_num) pos) ((div_lt_one pos).mpr (by linarith))
    (div_pos (by norm_num) pos) ((div_lt_one pos).mpr (by linarith))
  rw [back,forward] at h'
  exact h' centre

theorem faceLaw (e : E) (h : band e) :
    good e (if slack e = 0 then 5 else 6) := by
  split
  · exact zeroFace e h (by assumption)
  · exact positiveFace e h (lt_of_le_of_ne h.2.2.2.2.2.2.2.2.2 (Ne.symm (by assumption)))

theorem closedBoxes (e : E) (h : cover flat e ∨ cover weighted e ∨ cover axis e) :
    good e (if slack e = 0 then 5 else 6) :=
  faceLaw e (boxes h)
end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.faceLaw
#print axioms IntervalCertificates.Room.closedBoxes
