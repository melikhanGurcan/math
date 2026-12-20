import IntervalCertificates.ClockRouteEnvelope

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node
variable {m j : ℕ} {u v : Node}

/-- Neither duplicated slope, nor either auxiliary row, wins the envelope. -/
theorem other (hm : 6 ≤ m) (hj : 1 ≤ j) (jm : j ≤ m)
    (vp : point v) (uv : s m u < s m v) (e : u = mate ∨ u = vault ∨ u = spur ∨ u = twin) :
    a m u - w m u*((j:ℝ)-1) < (s m v-s m u)*power m j := by
  have mm := large hm
  have hi := tall hm
  have l := Skip.broadPower jm
  have h := powPos m j
  have z := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<6) (mm.trans hi)) h
  rcases e with rfl|rfl|rfl|rfl
  · rcases vp with rfl|rfl|rfl <;> simp only [a,w,due,s] at uv ⊢ <;> linarith
  · have g : box m * power m j ≥ a m vault :=
      (roof hm (bridgeIn m)).trans (le_mul_of_one_le_right (sizeNonneg m) (one_le_pow₀ (by norm_num)))
    have jw : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hj)
    have t := mul_nonneg (weights hm vault) jw
    rcases vp with rfl|rfl|rfl <;> simp only [s] at uv ⊢ <;> linarith only [uv,g,t,h]
  · rcases vp with rfl|rfl|rfl <;> simp only [a,w,due,s] at uv ⊢
    · linarith
    · linarith
    linarith only [bonus hm hj]
  rcases vp with rfl|rfl|rfl <;> simp only [a,w,due,s] at uv ⊢ <;> linarith

theorem chosen (hm : 6 ≤ m) (hj : 1 ≤ j) (jm : j ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m)
      ((j:ℝ)-1) (power m j) (leftRow j) (rightRow j) := by
  obtain ⟨hl,sl,hd,hw⟩ := lineAt hj jm
  obtain ⟨hr,hb,hv⟩ := points m j
  have hp := powPos m j
  refine pin hl hr ((neg_nonpos.mpr (sizeNonneg m)).trans hp.le)
    ⟨sl,by simp only [a,hd,hw,hb,hv]; linarith⟩ ?_
  intro u hu v h uv
  have g := mul_pos (sub_pos.mpr uv) hp
  by_cases vp : point v
  · have eq : b m v = 0 ∧ w m v = 0 := by
      rcases vp with rfl|rfl|rfl <;> simp [b,w]
    suffices z : a m u - w m u*((j:ℝ)-1) ≤ (s m v-s m u)*power m j ∧
        (a m u - w m u*((j:ℝ)-1) = (s m v-s m u)*power m j → u = leftRow j ∧ v = rightRow j) by
      rw [eq.1,eq.2]
      exact ⟨by linarith only [z.1],fun f => z.2 (by linarith only [f])⟩
    cases u with
    | stair i =>
      obtain ⟨t,k⟩ := stairIn.mp hu
      rw [← leftStair t] at uv ⊢
      exact principal hm (j := j) (by omega) k vp uv
    | lead => exact principal hm (j := j) (i := 1) le_rfl (by omega) vp uv
    | rear => exact principal hm (j := j) (i := 2) (by decide) (by omega) vp uv
    | west | origin | east =>
      simp only [a,w,zero_mul,sub_zero]
      exact ⟨g.le,fun f => (g.ne f).elim⟩
    | _ =>
      have lt := other hm hj jm vp uv (by simp)
      exact ⟨lt.le,fun f => (lt.ne f).elim⟩
  have upperB : b m v = box m := by cases v <;> simp [point] at vp <;> rfl
  have rn : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hj)
  have lt : a m u - w m u*((j:ℝ)-1)+s m u*power m j <
      b m v + w m v*((j:ℝ)-1)+s m v*power m j := by
    linarith only [upperB,g,roof hm hu,mul_nonneg (weights hm u) rn,mul_nonneg (weights hm v) rn]
  exact ⟨lt.le,fun f => (lt.ne f).elim⟩

theorem chosenStair (hm : 6 ≤ m) (hj : 3 ≤ j) (jm : j ≤ m) :
    selects (A m) (a m) (b m) (s m) (w m) (-box m)
      ((j:ℝ)-1) (power m j) (stair j) origin := by
  rw [← leftStair hj, ← rightStair hj]
  exact chosen hm (by omega) jm

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
