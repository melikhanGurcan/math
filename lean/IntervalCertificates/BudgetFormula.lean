import IntervalCertificates.BudgetReserve

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

variable {I L G : Type} [Fintype I] [Fintype L] [Nonempty L]
  [DecidableEq I] [DecidableEq L] [DecidableEq G]

/-- A converse using one nominal wall, clock zero and the same labels at
    both receivers. All the dropped paths in this witness are echoes. -/
theorem construct {z : Room I L G} (sep : Separated z)
    {d f : Bool → ℕ} {q : ℕ} {j : G} (h : permits z d f q j) :
    ∃ e S p, S.card = q ∧ Valid z d f (z.wall j) 0 e S (fun _ => p) := by
  obtain ⟨P,sub,k,c,hM,drop,need⟩ := realizePairs _ _ _ (maxMatching z j)
    (fun i _ => edgeTwo z i) h
  obtain ⟨S,ps,_,hs⟩ := exists_subsuperset_card_eq (subset_univ P)
    (show P.card ≤ q by omega) (show q ≤ (univ : Finset I).card by simpa using hM)
  obtain ⟨a,ha⟩ := allocate (S \ P) (P.biUnion (edge z))
  refine ⟨_,S,assign z P S a,hs,(sep.interior j).1,(sep.interior j).2,
    by norm_num,fun y => ⟨timeAssign sep sub S a y,?_,?_⟩⟩
  · rw [costAssign z ps]
    exact le_trans (by omega : S.card - P.card ≤ cap d) (cap_le d y)
  · apply le_trans _ (card_le_card (hitsAssign z ps a))
    apply le_trans _ ha
    rw [card_sdiff_of_subset ps]
    have := cap_le f y
    omega

/-- Exact count formula for separated catalogues. The left side quantifies
    over real wall, offset and emission times and over the two path readouts.
    The right side contains just the finite graph statistics and budgets. -/
theorem formula [Nonempty G] {z : Room I L G} (sep : Separated z)
    (d f : Bool → ℕ) (q : ℕ) :
    Feasible z d f q ↔ ∃ j : G, Admitted (Fintype.card L) (Fintype.card I)
      (cap d) (cap f) (band z j).card ((band z j).biUnion (edge z)).card
      (matching z j).card q := by
  constructor
  · exact necessary sep
  · rintro ⟨j,h⟩
    obtain ⟨e,S,p,r,w⟩ := construct sep (j := j) h
    exact ⟨z.wall j,0,e,S,fun _ => p,r,w⟩

/-- Feasibility stays unchanged across all shifts preserving the same
    timing separation and the same graph. -/
theorem shiftStable [Nonempty G] {z : Room I L G}
    (sep : Separated z) (t : Bool → L → ℝ) (small : ∀ y i, |t y i| < 1)
    (d f : Bool → ℕ) (q : ℕ) :
    Feasible {z with shift := t} d f q ↔ Feasible z d f q := by
  have now : Separated {z with shift := t} :=
    ⟨small,sep.apart,sep.interior,sep.grid,sep.length,sep.other⟩
  rw [formula now,formula sep]
  rfl

end
end IntervalCertificates.Acoustic.Budget
