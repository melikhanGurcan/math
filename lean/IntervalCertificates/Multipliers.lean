import IntervalCertificates.Reduction
import IntervalCertificates.WordCounts
import IntervalCertificates.Lift
import IntervalCertificates.Cover
import IntervalCertificates.Supports

/- Identify the enumeration with actual normalized real weights. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

theorem wordDistinct {w v : Word m} (h : footprint w = footprint v) : w = v := by
  funext i
  have ha : w i ≠ .b ↔ v i ≠ .b := by
    simpa [footprint,A,usesFirst] using (show A i ∈ footprint w ↔ A i ∈ footprint v by rw [h])
  have hb : w i ≠ .a ↔ v i ≠ .a := by
    simpa [footprint,B,usesSecond] using (show B i ∈ footprint w ↔ B i ∈ footprint v by rw [h])
  cases hw : w i <;> cases hv : v i <;> simp_all

/-- Every cover contains the full support of some normalized real certificate. -/
theorem coversIff (S : Finset (Row m)) :
    Covers S ↔ ∃ u : Weights m, Normal u ∧ rows u ⊆ S := by
  constructor
  · intro h
    obtain ⟨w,hw,hs⟩ := coverWord S h
    obtain ⟨u,hu,he⟩ := liftWord w hw
    exact ⟨u,hu,he.symm ▸ hs⟩
  · rintro ⟨u,hu,hs⟩ F hf
    obtain ⟨r,hr,hr'⟩ := normalCovers hu F hf
    exact ⟨r,hr,hs hr'⟩

theorem coverLower {S : Finset (Row m)} (h : Covers S) :
    (5*m+4)/3 ≤ S.card := by
  obtain ⟨u,hu,hs⟩ := (coversIff S).mp h
  exact (normalLower hu).trans (card_le_card hs)

private theorem chosen (w : OptWord m ((5*m+4)/3)) :
    ∃ u : OptCert m ((5*m+4)/3), rows u.val = footprint w.val := by
  obtain ⟨u,h,hf⟩ := liftWord w.val w.property.1
  exact ⟨⟨u,h,by rw [hf]; exact w.property.2⟩,hf⟩

/-- A bijection preserving every positive row, in both directions. -/
theorem supportBijection (m : ℕ) :
    ∃ e : OptWord m ((5*m+4)/3) ≃ OptCert m ((5*m+4)/3),
      ∀ w, rows (e w).val = footprint w.val := by
  let f : OptWord m ((5*m+4)/3) → OptCert m ((5*m+4)/3) :=
    fun w => Classical.choose (chosen w)
  have spec (w) : rows (f w).val = footprint w.val := Classical.choose_spec (chosen w)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply wordDistinct
      rw [← spec,← spec,h]
    · intro u
      obtain ⟨w,hw,hs⟩ := coverWord _ (normalCovers u.property.1)
      have hmin := coverLower (footprintCovers w hw)
      have he := eq_of_subset_of_card_le hs (u.property.2.le.trans hmin)
      let v : OptWord m ((5*m+4)/3) := ⟨w,hw,by unfold cost; rw [he,u.property.2]⟩
      refine ⟨v,Subtype.ext ?_⟩
      exact normalUnique (f v).property.1 u.property.1 ((spec v).trans he) (f v).property.2
  exact ⟨Equiv.ofBijective f hf,spec⟩

def nShortest (m : ℕ) : ℕ :=
  let q := m/3
  if m%3 = 0 then 2*q+2 else if m%3 = 1 then (q+1)*(2*q+5) else 1

theorem costMultiplicity (m : ℕ) :
    (allCosts m).count ((5*m+4)/3) = nShortest m := by
  obtain ⟨h₀,h₁,h₂⟩ := shortestCounts (m/3)
  have split : m = 3*(m/3) ∨ m = 3*(m/3)+1 ∨ m = 3*(m/3)+2 := by omega
  rcases split with h|h|h
  · have eq : (5*m+4)/3 = 5*(m/3)+1 := by omega
    have he : nShortest m = 2*(m/3)+2 := by simp [nShortest,show m%3 = 0 by omega]
    rw [he,eq,show allCosts m = allCosts (3*(m/3)) from congrArg _ h]
    exact h₀.2.1
  · have eq : (5*m+4)/3 = 5*(m/3)+3 := by omega
    have he : nShortest m = (m/3+1)*(2*(m/3)+5) := by simp [nShortest,show m%3 = 1 by omega]
    rw [he,eq,show allCosts m = allCosts (3*(m/3)+1) from congrArg _ h]
    exact h₁.2.1
  · have eq : (5*m+4)/3 = 5*(m/3)+4 := by omega
    have he : nShortest m = 1 := by simp [nShortest,show m%3 = 2 by omega]
    rw [he,eq,show allCosts m = allCosts (3*(m/3)+2) from congrArg _ h]
    exact h₂.2.1

/-- The closed form counts real normalized certificates themselves. -/
theorem certificateCount (m : ℕ) :
    Nonempty (OptCert m ((5*m+4)/3) ≃ Fin (nShortest m)) := by
  obtain ⟨e,_⟩ := supportBijection m
  obtain ⟨b⟩ := wordCard m ((5*m+4)/3)
  exact ⟨(e.symm.trans b).trans (finCongr (costMultiplicity m))⟩

theorem minimumExists (m : ℕ) :
    ∃ u : Weights m, Normal u ∧ (rows u).card = (5*m+4)/3 := by
  obtain ⟨e⟩ := certificateCount m
  have pos : 0 < nShortest m := by
    unfold nShortest
    dsimp
    split
    · omega
    · split
      · exact Nat.mul_pos (by omega) (by omega)
      · omega
  exact ⟨_,(e.symm ⟨0,pos⟩).property⟩

end
end IntervalCertificates.Pentagons
