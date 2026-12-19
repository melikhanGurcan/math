import IntervalCertificates.Arrival

namespace IntervalCertificates.Acoustic.Arrival
noncomputable section
set_option maxHeartbeats 1600000

/-- Maximum of the four left endpoints for the emission time. -/
def first (W c x ε a b d f : ℝ) : ℝ :=
  max (max (a-x-ε) (b+x-W-ε)) (max (d-x+1-c-ε) (f+x+1-W-c-ε))

theorem first_le {W c x ε a b d f e : ℝ} (h : Fits W c x ε a b d f e) :
    first W c x ε a b d f ≤ e := by
  simp only [Fits, abs_le] at h
  simp only [first, max_le_iff]
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem bands_of_fits {W c x ε a b d f e : ℝ} (h : Fits W c x ε a b d f e) :
    Bands W c x ε a b d f := by
  simp only [Fits, abs_le] at h
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := h
  simp only [Bands, abs_le]
  repeat' first | constructor | linarith

theorem first_fits {W c x ε a b d f : ℝ} (hr : 0 ≤ ε)
    (h : Bands W c x ε a b d f) :
    Fits W c x ε a b d f (first W c x ε a b d f) := by
  simp only [Bands, abs_le] at h
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := h
  let e := first W c x ε a b d f
  have lo : a-x-ε ≤ e ∧ b+x-W-ε ≤ e ∧ d-x+1-c-ε ≤ e ∧ f+x+1-W-c-ε ≤ e := by
    have u : e ≤ e := le_rfl
    unfold e first at u
    rw [max_le_iff, max_le_iff, max_le_iff] at u
    exact ⟨u.1.1,u.1.2,u.2⟩
  have hi : e ≤ a-x+ε ∧ e ≤ b+x-W+ε ∧ e ≤ d-x+1-c+ε ∧ e ≤ f+x+1-W-c+ε := by
    simp only [e, first, max_le_iff]
    repeat' first | constructor | linarith
  obtain ⟨la, lb, ld, lf⟩ := lo
  obtain ⟨ua, ub, ud, uf⟩ := hi
  change Fits W c x ε a b d f e
  simp only [Fits, abs_le]
  repeat' first | constructor | linarith only [la,lb,ld,lf,ua,ub,ud,uf]

/-- Eliminate an unrestricted emission time exactly, including zero
    tolerance and all degenerate intersections. -/
theorem fits_iff (W c x ε a b d f : ℝ) (hr : 0 ≤ ε) :
    (∃ e, Fits W c x ε a b d f e) ↔ Bands W c x ε a b d f :=
  ⟨fun ⟨_, h⟩ => bands_of_fits h, fun h => ⟨_, first_fits hr h⟩⟩

end
end IntervalCertificates.Acoustic.Arrival
