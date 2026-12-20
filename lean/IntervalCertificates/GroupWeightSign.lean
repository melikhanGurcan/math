import IntervalCertificates.GroupCountUniform

/- Signed switch values. Every negative edge can be fixed at its
   original status. The same clipping works after range reduction. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H Z L U : Edges} {N s D F p q lo hi : ℕ}
variable {w : Finset ℕ → ℤ} {b : ℤ}

def pinned (w : Finset ℕ → ℤ) (E H : Edges) :=
  E ∪ H.filter (fun e => w e < 0)

def permitted (w : Finset ℕ → ℤ) (H Z : Edges) :=
  H ∪ Z.filter (fun e => 0 ≤ w e)

def clipped (w : Finset ℕ → ℤ) (e : Finset ℕ) := max 0 (w e)

theorem pinWindow (a : Window N s D F E H Z L U) (w : Finset ℕ → ℤ) :
    ∃ A B, Window N s D F (pinned w E H) H (permitted w H Z) A B ∧
      B \ A = (U \ L).filter (fun e => 0 ≤ w e) := by
  let A := pinned w L H
  let B := permitted w H U
  have low : L ⊆ A := subset_union_left
  have left : A ⊆ H := union_subset a.left (filter_subset _ _)
  have right : H ⊆ B := subset_union_left
  have high : B ⊆ U := union_subset a.right (filter_subset _ _)
  have ll : pinned w E H ⊆ A := union_subset_union a.low (Subset.refl _)
  have hh : B ⊆ permitted w H Z :=
    union_subset_union (Subset.refl _) (filter_subset_filter _ a.high)
  refine ⟨A,B,⟨ll,left,right,hh,fun i => (a.interior A low (left.trans a.right) i).trans
    (a.interior B (a.left.trans right) high i).symm⟩,?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨yes,no⟩ := mem_sdiff.mp h
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨high yes,fun m => no (low m)⟩,?_⟩
    rcases mem_union.mp yes with p | m
    · exact le_of_not_gt fun lt => no (mem_union_right _ (mem_filter.mpr ⟨p,lt⟩))
    exact (mem_filter.mp m).2
  · intro h
    obtain ⟨cut,sign⟩ := mem_filter.mp h
    obtain ⟨m,n⟩ := mem_sdiff.mp cut
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨m,sign⟩),?_⟩
    intro member
    exact not_lt_of_ge sign (mem_filter.mp ((mem_union.mp member).resolve_left n)).2

theorem signedWindows (upperMask : H ⊆ Z) :
    (∃ L U, Window N s D F E H Z L U ∧ b ≤ weight w (U \ L)) ↔
    (∃ L U, Window N s D F (pinned w E H) H (permitted w H Z) L U ∧
      b ≤ weight (clipped w) (U \ L)) := by
  constructor
  · rintro ⟨L,U,a,le⟩
    obtain ⟨A,B,t,eq⟩ := pinWindow a w
    refine ⟨A,B,t,le.trans ?_⟩
    rw [eq]
    unfold weight
    rw [sum_filter]
    apply sum_le_sum
    intro e _
    split
    · exact le_max_right ..
    next h => exact (lt_of_not_ge h).le
  · rintro ⟨L,U,a,le⟩
    have sub : E ⊆ L := subset_union_left.trans a.low
    have high : U ⊆ Z := by
      intro e h
      rcases mem_union.mp (a.high h) with m | p
      · exact upperMask m
      exact (mem_filter.mp p).1
    refine ⟨L,U,⟨sub,a.left,a.right,high,a.same⟩,?_⟩
    apply le.trans
    apply le_of_eq
    apply sum_congr rfl
    intro e h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    apply max_eq_right
    rcases mem_union.mp (a.high m) with p | u
    · exact le_of_not_gt fun lt => n (a.low (mem_union_right _ (mem_filter.mpr ⟨p,lt⟩)))
    exact (mem_filter.mp u).2

theorem signedAcross (sim : Simple V Z) (high : H ⊆ Z) (pq : p ≤ q) (lh : lo ≤ hi) :
    (∃ L U, E ⊆ L ∧ L ⊆ H ∧ H ⊆ U ∧ U ⊆ Z ∧ Across N F p q lo hi L U ∧
      b ≤ weight w (U \ L)) ↔
    (∃ L U, Window N hi (testBudget N F p q hi H) F (pinned w E H) H
      (permitted w H (rangeMask N F p q hi H Z)) L U ∧ b ≤ weight (clipped w) (U \ L)) := by
  rw [← signedWindows (rangeMaskBounds high N F p q hi).1]
  constructor
  · rintro ⟨L,U,u,v,t,a,x,c⟩
    exact ⟨L,U,(rangeReduction sim pq lh).mp ⟨u,v,t,a,x⟩,c⟩
  · rintro ⟨L,U,h,c⟩
    obtain ⟨u,v,t,a,x⟩ := (rangeReduction sim pq lh).mpr h
    exact ⟨L,U,u,v,t,a,x,c⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
