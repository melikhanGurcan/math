import IntervalCertificates.HiddenResidual

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {J : Type} [DecidableEq J]

/-- Alternate the entries of a finite list sorted by a real key,
    breaking ties arbitrarily. Every lower set has discrepancy 0 or 1. -/
theorem alternate (f : J → ℝ) (s : Finset J) :
    ∃ a b : Finset J, a ∪ b = s ∧ Disjoint a b ∧
      b.card ≤ a.card ∧ a.card ≤ b.card + 1 ∧
      ∀ (p : J → Prop) [DecidablePred p],
        (∀ i j, f i ≤ f j → p j → p i) →
        (b.filter p).card ≤ (a.filter p).card ∧
        (a.filter p).card ≤ (b.filter p).card + 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s = ∅
    · exact ⟨∅,∅,by simp [e],by simp,by simp,by simp,by simp⟩
    obtain ⟨i,hi,left⟩ := exists_min_image s f (nonempty_iff_ne_empty.mpr e)
    obtain ⟨a,b,u,d,h,k,q⟩ := ih _ (erase_ssubset hi)
    have nb : i ∉ b := by
      intro hb
      exact notMem_erase _ _ (u ▸ mem_union_right a hb)
    have na : i ∉ a := by
      intro ha
      exact notMem_erase _ _ (u ▸ mem_union_left b ha)
    refine ⟨insert i b,a,?_,disjoint_insert_left.mpr ⟨na,d.symm⟩,?_,?_,?_⟩
    · rw [insert_union,union_comm b a,u,insert_erase hi]
    · rw [card_insert_of_notMem nb]; omega
    · rw [card_insert_of_notMem nb]; omega
    intro p inst mono
    obtain ⟨l,r⟩ := q p mono
    rw [filter_insert]
    by_cases v : p i
    · rw [if_pos v,card_insert_of_notMem (show i ∉ b.filter p from
        fun h => nb (mem_filter.mp h).1)]
      omega
    rw [if_neg v]
    have ea : a.filter p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨a₁,a₂⟩ := mem_filter.mp hj
      have sub : j ∈ s.erase i := u ▸ mem_union_left b a₁
      exact v (mono i j (left j (mem_erase.mp sub).2) a₂)
    simp only [ea,card_empty] at l ⊢
    omega

def stripe (f : J → ℝ) (s : Finset J) (x ε : ℝ) :=
  s.filter fun i => |x - f i| ≤ ε

omit [DecidableEq J] in
theorem stripeCount (f : J → ℝ) (s : Finset J) (x : ℝ) {ε : ℝ} (pos : 0 ≤ ε) :
    (s.filter fun i => f i < x - ε).card + (stripe f s x ε).card =
      (s.filter fun i => f i ≤ x + ε).card := by
  classical
  have d : Disjoint (s.filter fun i => f i < x - ε) (stripe f s x ε) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h := (mem_filter.mp hi).2
    have k := abs_le.mp (mem_filter.mp hj).2
    linarith
  rw [← card_union_of_disjoint d]
  congr 1
  ext i
  simp only [stripe,mem_filter,mem_union,abs_le]
  constructor
  · rintro (⟨h,k⟩|⟨h,u,v⟩) <;> exact ⟨h,by linarith⟩
  rintro ⟨h,k⟩
  by_cases e : f i < x - ε
  · exact Or.inl ⟨h,e⟩
  exact Or.inr ⟨h,by linarith,by linarith⟩

/-- Balanced total sizes and discrepancy at most one on every closed interval. -/
theorem balance (f : J → ℝ) (s : Finset J) (h : ℕ) (size : s.card ≤ 2*h) :
    ∃ a b : Finset J, a ∪ b = s ∧ Disjoint a b ∧ a.card ≤ h ∧ b.card ≤ h ∧
      ∀ x ε : ℝ, 0 ≤ ε →
        (stripe f a x ε).card ≤ (stripe f b x ε).card + 1 ∧
        (stripe f b x ε).card ≤ (stripe f a x ε).card + 1 := by
  obtain ⟨a,b,u,d,l,r,q⟩ := alternate f s
  have tot := card_union_of_disjoint d
  rw [u] at tot
  refine ⟨a,b,u,d,by omega,by omega,?_⟩
  intro x ε pos
  have m := q (fun i => f i < x - ε) (fun _ _ e k => lt_of_le_of_lt e k)
  have n := q (fun i => f i ≤ x + ε) (fun _ _ e k => le_trans e k)
  have c := stripeCount f a x pos
  have k := stripeCount f b x pos
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual
