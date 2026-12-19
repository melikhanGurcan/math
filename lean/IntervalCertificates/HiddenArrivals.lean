import IntervalCertificates.HiddenMasks
import IntervalCertificates.BudgetPhysical

namespace IntervalCertificates.Acoustic.Hidden
open Finset Budget
noncomputable section
variable {I L G : Type} [DecidableEq I] [DecidableEq L]

/-- All paths arrive. Only occupied labels can be suppressed.
    Timing uses the same wall, clock and emission for both receivers. -/
def Feasible (d : Report L) (z : Room I L G) (q : ℕ) :=
  ∃ (W c : ℝ) (e : I → ℝ) (s : Finset I) (p : Bool → Readout I L),
    s.card = q ∧ z.lo ≤ W ∧ W ≤ z.hi ∧ |c| ≤ 2 ∧
    ∀ y, Timed z W c e s y (p y) ∧ s ⊆ (p y).A ∧ s ⊆ (p y).E ∧
      d.Accept y (s.biUnion (mask (p y)))

variable {d : Report L} {z : Room I L G} [Fintype I] [DecidableEq G]

omit [Fintype I] [DecidableEq G] in
theorem occupied (sep : Separated z) {W c : ℝ} {e : I → ℝ}
    {s : Finset I} {p : Bool → Readout I L} (lo : z.lo ≤ W) (hi : W ≤ z.hi)
    (tm : ∀ y, Timed z W c e s y (p y))
    (y : Bool) (a : s ⊆ (p y).A) (b : s ⊆ (p y).E) :
    s.biUnion (mask (p y)) = s.biUnion (edge z) := by
  have pair (i : I) (h : i ∈ s) : mask (p y) i = edge z i := by
    obtain ⟨u,v,_⟩ := pairAlignment sep lo hi tm h (a h) (b h)
    ext l
    rw [mask_iff,edge,u,v]
    simp only [a h,b h,true_and,mem_insert,mem_singleton]
  ext l
  simp only [mem_biUnion]
  exact exists_congr fun i => and_congr_right fun h => by rw [pair i h]

/-- No edge assignments are imposed on the input timing variables. -/
theorem project [Nonempty G] (sep : Separated z) {q : ℕ} (ok : Feasible d z q) :
    ∃ j, d.Works (band z j) (edge z) q := by
  obtain ⟨W,c,e,s,p,hq,lo,hi,_,h⟩ := ok
  have tm (y : Bool) := (h y).1
  obtain ⟨j,g⟩ := singleGroup sep lo hi tm
  refine ⟨j,s,?_,hq,?_⟩
  · intro i hs
    exact mem_filter.mpr ⟨mem_univ _,g i hs
      ⟨false,(h false).2.1 hs,(h false).2.2.1 hs⟩⟩
  intro y
  rw [← occupied sep lo hi tm y (h y).2.1 (h y).2.2.1]
  exact (h y).2.2.2

theorem realize (sep : Separated z) {j : G} {q : ℕ}
    (ok : d.Works (band z j) (edge z) q) : Feasible d z q := by
  obtain ⟨s,sub,hq,h⟩ := ok
  let p := assign z s s z.first
  have tm (y : Bool) := timeAssign sep sub s z.first y
  have eq (y : Bool) : s.biUnion (mask p) = s.biUnion (edge z) :=
    occupied (p := fun _ => p) sep (sep.interior j).1 (sep.interior j).2 tm y
      Subset.rfl Subset.rfl
  refine ⟨_,_,_,s,fun _ => p,hq,(sep.interior j).1,(sep.interior j).2,
    by norm_num,fun y => ⟨tm y,Subset.rfl,Subset.rfl,?_⟩⟩
  rw [eq y]
  exact h y

theorem formula [Nonempty G] (sep : Separated z) (d : Report L) (q : ℕ) :
    Feasible d z q ↔ ∃ j, d.floor (band z j) (edge z) ≤ q ∧
      ∃ u, d.Live (band z j) (edge z) u ∧ q ≤ (allowed (band z j) (edge z) u).card := by
  have iff (j : G) := d.disjunction (a := band z j) (f := edge z)
    (fun i _ => edgeTwo z i) q
  constructor
  · intro h
    obtain ⟨j,w⟩ := project sep h
    exact ⟨j,(iff j).mp w⟩
  rintro ⟨j,h⟩
  exact realize sep ((iff j).mpr h)

variable {n N g : ℕ}

/-- The separated catalogue permits arbitrary independent jitter within
    the window radius and unequal hidden-label budgets. -/
theorem exactCounts (s : Schedule I n N g) (d : Report (Fin N)) (q : ℕ) :
    Feasible d s.room q ↔ ∃ j, d.floor (band s.room j) (edge s.room) ≤ q ∧
      ∃ u, d.Live (band s.room j) (edge s.room) u ∧
        q ≤ (allowed (band s.room j) (edge s.room) u).card := by
  letI : Nonempty (Fin g) := ⟨⟨0,s.hg⟩⟩
  exact formula s.separated d q

end
end IntervalCertificates.Acoustic.Hidden
