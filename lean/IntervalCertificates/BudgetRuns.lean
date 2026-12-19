import IntervalCertificates.BudgetPhysical
import IntervalCertificates.IsolatedRuns

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

variable {I L G : Type} [Fintype I] [DecidableEq L] [DecidableEq G]

def statistics (z : Room I L G) (j : G) : Isolated.Group :=
  ⟨(band z j).card,((band z j).biUnion (edge z)).card,(matching z j).card⟩

theorem statisticValid (z : Room I L G) {n : ℕ} (j : G)
    (distinct : ∀ i, z.first i ≠ z.last i)
    (bound : ((band z j).biUnion (edge z)).card ≤ n) :
    Isolated.Valid n (statistics z j) := by
  classical
  refine ⟨bound,twoSlots (edge z) (band z j) (fun i _ => edgeTwo z i),?_⟩
  intro many
  change 2 ≤ ((band z j).biUnion (edge z)).card at many
  obtain ⟨l,h⟩ := card_pos.mp (show 0 < ((band z j).biUnion (edge z)).card by omega)
  obtain ⟨i,s,_⟩ := mem_biUnion.mp h
  have e : Packed (edge z) {i} := by
    unfold Packed
    rw [singleton_biUnion,card_singleton]
    exact card_pair (distinct i)
  have := (maxMatching z j).2.2 {i} (singleton_subset_iff.mpr s) e
  rw [card_singleton] at this
  exact this

variable [Fintype G]

def summary (z : Room I L G) (i : ℕ) : Isolated.Group :=
  if h : i < Fintype.card G then statistics z ((Fintype.equivFin G).symm ⟨i,h⟩)
  else ⟨0,0,0⟩

theorem summaryEq (z : Room I L G) (i : Fin (Fintype.card G)) :
    summary z i.val = statistics z ((Fintype.equivFin G).symm i) :=
  dif_pos i.isLt

theorem sumSizes (z : Room I L G) :
    (∑ i ∈ range (Fintype.card G), (summary z i).m) = Fintype.card I := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [summaryEq]
  rw [Equiv.sum_comp (Fintype.equivFin G).symm (fun j => (statistics z j).m)]
  change (∑ j : G, (univ.filter fun i : I => z.tag i = j).card) = _
  rw [sum_card_fiberwise_eq_card_filter]
  simp

variable [DecidableEq I] [Fintype L] [Nonempty G] [Nonempty L]

/-- Upper bounds on the number of disconnected runs for actual reports,
    with bounds on both the incident labels per group and total sites. -/
theorem runBound {z : Room I L G} (sep : Separated z)
    (distinct : ∀ i, z.first i ≠ z.last i)
    {n : ℕ} (bound : ∀ j, ((band z j).biUnion (edge z)).card ≤ n)
    {d f : Bool → ℕ} {r : ℕ} {u : ℕ → ℕ} (multi : 2 ≤ r)
    (ends : Isolated.Ends (Feasible z d f) r u) :
    Isolated.Enough n (Fintype.card L) (Fintype.card I) (cap d) (cap f) r := by
  have eq : Feasible z d f =
      Isolated.Counts (Fintype.card G) (Fintype.card L) (Fintype.card I)
        (cap d) (cap f) (summary z) := by
    funext q
    apply propext
    rw [formula sep]
    constructor
    · rintro ⟨j,h⟩
      refine ⟨_,((Fintype.equivFin G) j).isLt,?_⟩
      rw [summaryEq,Equiv.symm_apply_apply]
      exact h
    · rintro ⟨i,hi,h⟩
      rw [summaryEq z ⟨i,hi⟩] at h
      exact ⟨_,h⟩
  rw [eq] at ends
  apply Isolated.necessary ends _ multi (sumSizes z)
  intro i hi
  rw [summaryEq z ⟨i,hi⟩]
  exact statisticValid z _ distinct (bound _)

namespace Schedule
variable {n N g : ℕ} (s : Schedule I n N g)

omit [DecidableEq I] in
theorem ordinaryLabels (j : Fin g) :
    ((band s.room j).biUnion (edge s.room)).card ≤ n := by
  apply le_trans _ (card_range n).le
  apply card_le_card_of_injOn Fin.val _ (fun _ _ _ _ e => Fin.ext e)
  intro a h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  have a₁ := s.order i
  have a₂ := s.ordinary i
  apply mem_range.mpr
  change a ∈ ({s.first i,s.last i} : Finset (Fin N)) at hi
  rcases mem_insert.mp hi with e|e
  · rw [e]
    omega
  rw [mem_singleton.mp e]
  exact a₂

theorem runRestrictions {d f : Bool → ℕ} {r : ℕ} {u : ℕ → ℕ} (multi : 2 ≤ r)
    (ends : Isolated.Ends (Feasible s.room d f) r u) :
    Isolated.Enough n N (Fintype.card I) (cap d) (cap f) r := by
  letI : Nonempty (Fin g) := ⟨⟨0,s.hg⟩⟩
  letI : Nonempty (Fin N) := ⟨s.initial⟩
  simpa only [Fintype.card_fin] using
    runBound s.separated (fun i => ne_of_lt (s.order i)) s.ordinaryLabels multi ends

end Schedule
end
end IntervalCertificates.Acoustic.Budget
