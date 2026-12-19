import IntervalCertificates.Distribution
import IntervalCertificates.LiftAt
import IntervalCertificates.SupportsAt
import IntervalCertificates.MatrixAt

/- Simultaneous, independent changes of every extra row. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ} {t : Fin m → ℝ}

theorem coversAtIff (ht : ∀ i, 1 < t i) (S : Finset (Row m)) :
    Covers S ↔ ∃ u : Weights m, NormalAt t u ∧ rows u ⊆ S := by
  constructor
  · intro h
    obtain ⟨w,hw,hs⟩ := coverWord S h
    obtain ⟨u,hu,he⟩ := liftAt t ht w hw
    exact ⟨u,hu,he.symm ▸ hs⟩
  · rintro ⟨u,hu,hs⟩ F hf
    obtain ⟨r,hr,hr'⟩ := normalCoversAt ht hu F hf
    exact ⟨r,hr,hs hr'⟩

theorem minimalRowsAt (ht : ∀ i, 1 < t i) {u : Weights m} (h : NormalAt t u) :
    IrredAt t u ↔ MinimalCover (rows u) := by
  constructor
  · intro g
    refine ⟨normalCoversAt ht h,?_⟩
    intro T hT hs
    obtain ⟨v,hv,hsub⟩ := (coversAtIff ht T).mp hT
    exact (g.2 v hv (Subset.trans hsub hs)).trans hsub
  · intro g
    exact ⟨h,fun v hv hs => g.2 _ (normalCoversAt ht hv) hs⟩

theorem uniqueAt {u v : Weights m} (h : IrredAt t u)
    (g : NormalAt t v) (hs : rows v ⊆ rows u) : u = v := by
  by_contra hn
  have eq := Subset.antisymm (h.2 v g hs) hs
  obtain ⟨z,hz,pr⟩ := pruneAt h.1 g eq hn
  exact pr.2 (h.2 z hz pr.1)

abbrev FamilyAt (t : Fin m → ℝ) := {u : Weights m // IrredAt t u}

theorem realizeAt (ht : ∀ i, 1 < t i) {S : Finset (Row m)} (h : MinimalCover S) :
    ∃ v : FamilyAt t, rows v.val = S := by
  obtain ⟨u,hu,hs⟩ := (coversAtIff ht S).mp h.1
  have eq := Subset.antisymm hs (h.2 _ (normalCoversAt ht hu) hs)
  exact ⟨⟨u,(minimalRowsAt ht hu).mpr (eq.symm ▸ h)⟩,eq⟩

theorem stableBijection (ht : ∀ i, 1 < t i) :
    ∃ e : Irreducibles m ≃ FamilyAt t, ∀ u, rows (e u).val = rows u.val := by
  have lift (u : Irreducibles m) : ∃ v : FamilyAt t, rows v.val = rows u.val :=
    realizeAt ht ((minimalRows u.property.1).mp u.property)
  let f : Irreducibles m → FamilyAt t := fun u => Classical.choose (lift u)
  have spec (u) : rows (f u).val = rows u.val := Classical.choose_spec (lift u)
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      apply Subtype.ext
      apply uniqueIrreducible a.property b.property.1
      rw [← spec,← spec,eq]
    · intro v
      have h := (minimalRowsAt ht v.property.1).mp v.property
      obtain ⟨u,hu,hs⟩ := (coversIff _).mp h.1
      have eq := Subset.antisymm hs (h.2 _ (normalCovers hu) hs)
      let a : Irreducibles m := ⟨u,(minimalRows hu).mpr (eq.symm ▸ h)⟩
      exact ⟨a,Subtype.ext (uniqueAt v.property (f a).property.1
        (le_of_eq ((spec a).trans eq))).symm⟩
  exact ⟨Equiv.ofBijective f bij,spec⟩

/-- The support choosing only the first row at each pair detects every obstruction. -/
theorem firstOnly (m : ℕ) :
    ∃ u : Irreducibles m, ∀ i, A i ∈ rows u.val ∧ B i ∉ rows u.val := by
  let w : Word m := fun _ => .a
  have hw : Legal w := by intro i; simp [w]
  have ess : Essential w := by intro i; simp [w]
  obtain ⟨u,hu,he⟩ := liftWord w hw
  refine ⟨⟨u,(irreducibleIff hu).mpr ⟨w,hw,ess,he⟩⟩,?_⟩
  intro i
  change A i ∈ rows u ∧ B i ∉ rows u
  rw [he]
  simp [footprint,A,B,uses,w]

theorem slopeNecessary {v : Weights m} (h : NormalAt t v)
    (hs : ∀ i, A i ∈ rows v ∧ B i ∉ rows v) : ∀ i, 1 < t i := by
  have zero (i) : v (B i) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (h.1 _)
    intro hp
    exact (hs i).2 (mem_filter.mpr ⟨mem_univ _,hp⟩)
  intro i
  have ha : 0 < v (A i.castSucc) := (mem_filter.mp (hs i.castSucc).1).2
  obtain ⟨p,q⟩ := h.2.1 i
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_right hle (h.1 (E i))
  linarith only [ha,zero i.castSucc,zero i.succ,p,q,hmul]

/-- Even the weaker requirement of merely realizing the old minimal supports
    as feasible supports forces every slope to lie in the same open range. -/
theorem sharpStability (t : Fin m → ℝ) :
    (∀ u : Irreducibles m, ∃ v, NormalAt t v ∧ rows v = rows u.val) ↔
    ∀ i, 1 < t i := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := firstOnly m
    obtain ⟨v,hv,he⟩ := h u
    exact slopeNecessary hv (by rw [he]; exact hu)
  · intro ht u
    obtain ⟨e,he⟩ := stableBijection ht
    exact ⟨(e u).val,(e u).property.1,he u⟩

theorem stableRange (ht : ∀ i, 1 < t i) :
    PrimalAt t ∅ (fun _ => (0,0)) 1 ∧
    ∀ x : Point m, ∀ ρ, PrimalAt t ∅ x ρ → 1 ≤ ρ := by
  obtain ⟨u,_⟩ := firstOnly m
  obtain ⟨v,hv,_⟩ := (sharpStability t).mpr ht u
  exact radiusOneAt hv

abbrev FibreAt (t : Fin m → ℝ) (k : ℕ) :=
  {v : FamilyAt t // (rows v.val).card + k = 2*m+1}

theorem stableFrequency (ht : ∀ i, 1 < t i) (k : ℕ) :
    Nonempty (FibreAt t k ≃ Fin (frequency (m+1) k)) := by
  obtain ⟨e,he⟩ := stableBijection ht
  obtain ⟨c⟩ := exactFibre m k
  have hs (v : FamilyAt t) : rows (e.symm v).val = rows v.val := by
    simpa using (he (e.symm v)).symm
  let b : SizeClass m k ≃ FibreAt t k :=
    { toFun u := ⟨e u.val,by rw [he]; exact u.property⟩
      invFun v := ⟨e.symm v.val,by rw [hs]; exact v.property⟩
      left_inv u := Subtype.ext (e.symm_apply_apply u.val)
      right_inv v := Subtype.ext (e.apply_symm_apply v.val) }
  exact ⟨b.symm.trans c⟩

end
end IntervalCertificates.Pentagons
