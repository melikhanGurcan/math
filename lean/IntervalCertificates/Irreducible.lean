import IntervalCertificates.Critical
import IntervalCertificates.Spectrum

/- Inclusion-minimal normalized supports may extend above the shortest size.
   No coordinate pattern outside this class is asserted to determine a point. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

theorem minimalRows {u : Weights m} (h : Normal u) :
    Irreducible u ↔ MinimalCover (rows u) := by
  constructor
  · intro g
    refine ⟨normalCovers h,?_⟩
    intro T ht hs
    obtain ⟨v,hv,hsub⟩ := (coversIff T).mp ht
    exact (g.2 v hv (Subset.trans hsub hs)).trans hsub
  · intro g
    exact ⟨h,fun v hv hs => g.2 _ (normalCovers hv) hs⟩

theorem uniqueIrreducible {u v : Weights m} (h : Irreducible u)
    (g : Normal v) (hs : rows v ⊆ rows u) : u = v := by
  by_contra hn
  have eq := Subset.antisymm (h.2 v g hs) hs
  obtain ⟨z,hz,pr⟩ := prune h.1 g eq hn
  exact pr.2 (h.2 z hz pr.1)

/-- A normalized point is inclusion-minimal precisely when its rows
    are the footprint of a legal word with all C positions protected. -/
theorem irreducibleIff {u : Weights m} (h : Normal u) :
    Irreducible u ↔ ∃ w : Word m, Legal w ∧ Essential w ∧ rows u = footprint w := by
  constructor
  · intro g
    obtain ⟨w,hw,hs⟩ := coverWord _ (normalCovers h)
    have cov := (minimalRows h).mp g
    have he := Subset.antisymm (cov.2 _ (footprintCovers w hw) hs) hs
    exact ⟨w,hw,(minimalIffEssential w hw).mp (he ▸ cov),he⟩
  · rintro ⟨w,hw,ess,he⟩
    rw [minimalRows h,he]
    exact (minimalIffEssential w hw).mpr ess

abbrev EssentialWords (m : ℕ) := {w : Word m // Legal w ∧ Essential w}
abbrev Irreducibles (m : ℕ) := {u : Weights m // Irreducible u}

theorem irreducibleBijection (m : ℕ) :
    ∃ e : EssentialWords m ≃ Irreducibles m, ∀ w, rows (e w).val = footprint w.val := by
  have lift (w : EssentialWords m) : ∃ u : Irreducibles m, rows u.val = footprint w.val := by
    obtain ⟨u,hu,eq⟩ := liftWord w.val w.property.1
    exact ⟨⟨u,(irreducibleIff hu).mpr ⟨_,w.property.1,w.property.2,eq⟩⟩,eq⟩
  let f : EssentialWords m → Irreducibles m := fun w => Classical.choose (lift w)
  have spec (w) : rows (f w).val = footprint w.val := Classical.choose_spec (lift w)
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      apply Subtype.ext
      apply wordDistinct
      rw [← spec,← spec,eq]
    · intro u
      obtain ⟨w,hw,ess,eq⟩ := (irreducibleIff u.property.1).mp u.property
      let a : EssentialWords m := ⟨w,hw,ess⟩
      refine ⟨a,Subtype.ext ?_⟩
      exact (uniqueIrreducible u.property (f a).property.1
        (le_of_eq ((spec a).trans eq.symm))).symm
  exact ⟨Equiv.ofBijective f bij,spec⟩

theorem irreducibleSizes (m s : ℕ) :
    (∃ u : Weights m, Irreducible u ∧ (rows u).card = s) ↔
      (5*m+4)/3 ≤ s ∧ s ≤ 2*m+1 := by
  rw [← essentialSizes]
  constructor
  · rintro ⟨u,h,hs⟩
    obtain ⟨w,hw,ess,eq⟩ := (irreducibleIff h.1).mp h
    exact ⟨w,hw,ess,by unfold cost; rw [← eq,hs]⟩
  · rintro ⟨w,hw,ess,hs⟩
    obtain ⟨u,hu,eq⟩ := liftWord w hw
    exact ⟨u,(irreducibleIff hu).mpr ⟨_,hw,ess,eq⟩,by rw [eq]; exact hs⟩

/-- Deficit k corresponds to exactly k occurrences of ACB. -/
theorem fibreBijection (m k : ℕ) :
    Nonempty ({w : EssentialWords m // acbCount w.val = k} ≃
      {u : Irreducibles m // (rows u.val).card + k = 2*m+1}) := by
  obtain ⟨e,h⟩ := irreducibleBijection m
  have iffCount (w : EssentialWords m) :
      acbCount w.val = k ↔ (rows (e w).val).card + k = 2*m+1 := by
    rw [h]
    have he := sizeByTriples _ w.property.2
    unfold cost at he
    omega
  have inv (u : Irreducibles m) (hu : (rows u.val).card + k = 2*m+1) :
      acbCount (e.symm u).val = k := by
    rw [iffCount,e.apply_symm_apply]
    exact hu
  exact ⟨{ toFun w := ⟨e w.val,(iffCount _).mp w.property⟩
           invFun u := ⟨e.symm u.val,inv _ u.property⟩
           left_inv w := Subtype.ext (e.symm_apply_apply w.val)
           right_inv u := Subtype.ext (e.apply_symm_apply u.val) }⟩

end
end IntervalCertificates.Pentagons
