import IntervalCertificates.GroupMaskSearch

/- Finite upper-bound certificates for the original, unsimplified target.
   A lower-bound certificate consists of a safe explicit edge set. -/
namespace IntervalCertificates.Acoustic.Capacity.Mask
open Finset Fill
noncomputable section

variable {A H U W : Edges} {N s D F m : ℕ} {K : ℕ → Prop}

/-- The splitting rule needs one proof for every possible first omission.
    Leaves use cardinality, a packing, or an obstruction with no optional edge.
    Members of a packing may share installed edges. -/
inductive Bound (N s D F : ℕ) (K : ℕ → Prop) (m : ℕ) : Edges → Edges → Prop where
  | size {A U : Edges} (small : U.card ≤ m) : Bound N s D F K m A U
  | packed {A U : Edges} (C : Finset Edges) (b : Bundle N s D F K A U C)
      (small : U.card ≤ m + C.card) : Bound N s D F K m A U
  | branch {A U : Edges} (W : Edges) (r : Priority) (sub : W ⊆ U)
      (bad : ¬ Safe N s D F K W)
      (children : ∀ e ∈ W \ A, Bound N s D F K m (forceBefore r A W e) (U.erase e)) :
      Bound N s D F K m A U

theorem sound (proof : Bound N s D F K m A U) : Fill.ceiling N s D F K A U ≤ m := by
  induction proof with
  | size small => exact maskBound.trans small
  | packed C b small =>
    apply boundIff.mpr
    intro H keep sub ok
    have := packing b keep sub ok
    omega
  | branch W r _ bad _ ih =>
    rw [split r bad]
    exact Finset.sup_le ih

/-- Completeness holds even when a policy is fixed in advance. -/
theorem complete (p : Policy N s D F K) (sub : A ⊆ U) (ub : Fill.ceiling N s D F K A U ≤ m) :
    Bound N s D F K m A U := by
  suffices aux : ∀ k : ℕ, ∀ A U : Edges, U.card < k → A ⊆ U →
      Fill.ceiling N s D F K A U ≤ m → Bound N s D F K m A U from
    aux (U.card + 1) A U (Nat.lt_succ_self U.card) sub ub
  intro k
  induction k with
  | zero => intro A U h; omega
  | succ k ih =>
    intro E Z depth ez top
    by_cases ok : Safe N s D F K Z
    · exact .size ((full ez ok).symm.le.trans top)
    obtain ⟨small,bad⟩ := p.valid E Z ez ok
    rw [split (p.rank E Z) bad] at top
    apply Bound.branch (p.pick E Z) (p.rank E Z) small bad
    intro e he
    apply ih _ _ _ (child _ ez small he) ((Finset.sup_le_iff.mp top) e he)
    have rm := card_erase_of_mem (small (mem_sdiff.mp he).1)
    have pos := card_pos.mpr (show Z.Nonempty from ⟨e,small (mem_sdiff.mp he).1⟩)
    omega

theorem boundCertificate (sub : A ⊆ U) :
    Bound N s D F K m A U ↔ Fill.ceiling N s D F K A U ≤ m :=
  ⟨sound,complete (fallback N s D F K) sub⟩

/-- Check the installed edges separately. This distinguishes an infeasible
    mask from a feasible one of optimum zero. -/
theorem exactCertificate (sub : A ⊆ U) :
    Safe N s D F K A ∧ Fill.ceiling N s D F K A U = m ↔
    (∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ Safe N s D F K H) ∧
      Bound N s D F K m A U := by
  constructor
  · rintro ⟨ok,eq⟩
    have lo := ceilingBound (Subset.refl _) sub ok
    exact ⟨slot sub ok (lo.trans eq.le) eq.ge,(boundCertificate sub).mpr eq.le⟩
  rintro ⟨⟨H,a,b,eq,ok⟩,proof⟩
  exact ⟨down a le_rfl ok,le_antisymm (sound proof) (eq.ge.trans (ceilingBound a b ok))⟩

end
end IntervalCertificates.Acoustic.Capacity.Mask
