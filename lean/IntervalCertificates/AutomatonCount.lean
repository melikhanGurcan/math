import IntervalCertificates.AutomatonPrune

namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open scoped Classical
variable {m : ℕ}

/-- The target of the counting problem is the range over *real*
    coefficient vectors of the entire support-family function. -/
def minimalOf (t : Fin m → ℝ) : Finset (Row m) → Prop :=
  fun S => ∃ u, IrredAt t u ∧ rows u = S

def selectedCount (m : ℕ) : ℕ := Fintype.card {w : Word m // selected w}

private theorem countRange (f : (Fin m → ℝ) → (Finset (Row m) → Prop))
    (h : ∀ s t, f s = f t ↔ family (digit ∘ s) = family (digit ∘ t)) :
    Fintype.card ↥(Set.range f) = selectedCount m := by
  let g : {w : Word m // selected w} → ↥(Set.range f) :=
    fun w => ⟨f (slope ∘ w.val),_,rfl⟩
  have inj : Function.Injective g := by
    intro x y e
    have eq := (h (slope ∘ x.val) (slope ∘ y.val)).mp (congrArg Subtype.val e)
    rw [realized,realized] at eq
    apply Subtype.ext
    exact toLex.injective (le_antisymm
      (canonicalIff.mp (selectedIff.mp x.property) _ eq.symm)
      (canonicalIff.mp (selectedIff.mp y.property) _ eq))
  have surj : Function.Surjective g := by
    rintro ⟨_,t,rfl⟩
    obtain ⟨w,⟨hw,e⟩,_⟩ := uniqueWord (digit ∘ t)
    refine ⟨⟨w,selectedIff.mpr hw⟩,Subtype.ext ((h (slope ∘ w) t).mpr ?_)⟩
    rw [realized]
    exact e
  exact (Fintype.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)).symm

theorem familyCount (m : ℕ) :
    Fintype.card ↥(Set.range (supportsOf (m := m))) = selectedCount m := by
  apply countRange
  intro s t
  rw [realFamily,realFamily]

theorem minimalCount (m : ℕ) :
    Fintype.card ↥(Set.range (minimalOf (m := m))) = selectedCount m := by
  apply countRange
  intro s t
  rw [← pairedCorrect,realComparison,← minimalSupportsIff]
  exact ⟨fun e U => iff_of_eq (congrFun e U),fun e => funext fun U => propext (e U)⟩

theorem countsEqual (m : ℕ) :
    Fintype.card ↥(Set.range (supportsOf (m := m))) =
      Fintype.card ↥(Set.range (minimalOf (m := m))) :=
  (familyCount m).trans (minimalCount m).symm

end
end IntervalCertificates.Pentagons.Automaton
