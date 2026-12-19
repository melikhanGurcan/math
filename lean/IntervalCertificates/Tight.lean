import IntervalCertificates.Face

/-! Strict slack excludes all but seven rows throughout the band. -/
namespace IntervalCertificates.Room
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

/-- A matching normalized dual cannot charge a row with strictly positive slack. -/
theorem strictRowZero {I J : Type} [Fintype I] [Fintype J]
    {M : I → J → ℝ} {b w u : I → ℝ} {r : ℝ} {x : J → ℝ}
    (du : matchingDual M b w r u) (hx : Feasible M b w r x)
    (i : I) (hs : dot (M i) x < b i + r * w i) : u i = 0 := by
  have hz : ∑ i, u i * dot (M i) x = 0 := by
    simp only [dot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, du.1.2, zero_mul, Finset.sum_const_zero]
  have eq : ∑ j, u j * (b j + r*w j - dot (M j) x) = 0 := by
    calc
      _ = dot u b + r * dot u w - ∑ j, u j * dot (M j) x := by
        unfold dot
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [hz,du.2.1]; linarith [du.2.2]
  have nonneg : ∀ j ∈ (Finset.univ : Finset I), 0 ≤ u j * (b j + r*w j - dot (M j) x) :=
    fun j _ => mul_nonneg (du.1.1 j) (sub_nonneg.mpr (hx.2 j))
  have eqi := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp eq i (Finset.mem_univ _)
  exact (mul_eq_zero.mp eqi).resolve_right (sub_pos.mpr hs).ne'

theorem pointOptimal (e : E) (h : band e) :
    Optimal (realRows sharedRows) (rhs e) (castVec sharedW) (val e) (point e) := by
  obtain ⟨_,ho⟩ := (faceLaw e h).1
  refine ⟨tubeSafe e ?_,ho.2⟩
  simpa using dilate e h 1 le_rfl (by norm_num)
      (by simpa using h.2.2.2.2.2.2.2.2.2)

theorem strictOutside (e : E) (h : band e)
    (i : Fin 26) (hi : i ∉ ({0,7,12,15,19,20,24} : Finset (Fin 26))) :
    dot (realRows sharedRows i) (point e) < rhs e i + val e * castVec sharedW i := by
  simp only [band,abs_le,U,V,val,slack] at h
  rcases h with ⟨⟨a,A⟩,⟨b,B⟩,⟨c,C⟩,⟨d,D⟩,⟨f,F⟩,⟨g,G⟩,⟨j,J⟩,vm,near,q⟩
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,point,rhs,dot,
      Fin.sum_univ_succ,X,Y,U,V,val] <;> linarith)

theorem outsideZero (e : E) (h : band e) (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) u) :
    ∀ i : Fin 26, i ∉ ({0,7,12,15,19,20,24} : Finset (Fin 26)) → u i = 0 :=
  fun i hi => strictRowZero du (pointOptimal e h).1 i (strictOutside e h i hi)

theorem row24Gap (e : E) :
    rhs e 24 + val e * castVec sharedW 24 - dot (realRows sharedRows 24) (point e) =
      slack e := by
  have idx : (24 : Fin 26) = ⟨24, by decide⟩ := rfl
  rw [idx]
  norm_num [realRows,castVec,sharedRows,sharedW,point,rhs,dot,Fin.sum_univ_succ,
      X,Y,U,V,val,slack]
  ring

theorem row24Zero (e : E) (h : band e) (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) u)
    (hp : 0 < slack e) : u 24 = 0 :=
  strictRowZero du (pointOptimal e h).1 24 (sub_pos.mp (by rw [row24Gap]; exact hp))

end
end IntervalCertificates.Room

#print axioms IntervalCertificates.Room.pointOptimal
#print axioms IntervalCertificates.Room.outsideZero
#print axioms IntervalCertificates.Room.row24Zero
