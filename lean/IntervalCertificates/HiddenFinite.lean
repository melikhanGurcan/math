import IntervalCertificates.HiddenMinmax
import IntervalCertificates.HiddenComparison

namespace IntervalCertificates.Acoustic.Hidden
open Finset
noncomputable section
variable {I : Type}

namespace Residual

def finiteLoad (t : I → ℝ) (ε : ℝ) (p : Finset I) :=
  p.sup fun i => (stripe t p (t i + ε) ε).card

/-- A nonempty window can be translated to start at its least hit.
    This tests a finite set of centres for arbitrary real input times. -/
theorem loadFinite (t : I → ℝ) (ε : ℝ) (p : Finset I) :
    load t ε p = finiteLoad t ε p := by
  apply le_antisymm
  · apply loadLe
    intro x
    by_cases e : stripe t p x ε = ∅
    · simp [e]
    obtain ⟨i,hi,left⟩ := exists_min_image _ t (nonempty_iff_ne_empty.mpr e)
    obtain ⟨mem,inside⟩ := mem_filter.mp hi
    have sub : stripe t p x ε ⊆ stripe t p (t i + ε) ε := by
      intro j hj
      obtain ⟨pres,k⟩ := mem_filter.mp hj
      have a := abs_le.mp inside
      have b := abs_le.mp k
      exact mem_filter.mpr ⟨pres,abs_le.mpr ⟨by linarith,by linarith [left j hj]⟩⟩
    exact (card_le_card sub).trans
      (Finset.le_sup (f := fun i => (stripe t p (t i + ε) ε).card) mem)
  exact Finset.sup_le (f := fun i => (stripe t p (t i + ε) ε).card)
    fun _ _ => atMost t ε p _

theorem finiteIff {t : I → ℝ} {ε : ℝ} {s : Finset I} {d h : ℕ} (pos : 0 ≤ ε) :
    Can t ε s d h ↔ ∀ p ⊆ s, p.card ≤ d + h * finiteLoad t ε p := by
  simp only [mixedIff pos,loadFinite]

end Residual

open Residual

def View.Certified (v : View) (t : I → ℝ) (s : Finset I) :=
  v.Hits t s ∧ ∀ p ⊆ v.outside t s, p.card ≤ v.drops + v.extra * finiteLoad t v.radius p

variable [DecidableEq I]

theorem View.certificateIff (v : View) (t : I → ℝ) (s : Finset I) :
    v.Observed t s ↔ v.Certified t s := by
  rw [v.observedIff,View.Checked,← deleteIff v.nonneg,finiteIff v.nonneg]
  rfl

/-- The shared wall, clock and emission times are preserved. Neither
    the individual deletion sets nor the unknown centres remain. -/
theorem continuousCertificates (v : Bool → View) (pos : I → ℝ) (lo hi : ℝ) (q : ℕ) :
    Continuous v pos lo hi q ↔
    ∃ (W c : ℝ) (e : I → ℝ) (s : Finset I), s.card = q ∧ lo ≤ W ∧ W ≤ hi ∧ |c| ≤ 2 ∧
      ∀ y, (v y).Certified (arrival pos W c e y) (paths s) := by
  simp only [Continuous,View.certificateIff]

end
end IntervalCertificates.Acoustic.Hidden
