import IntervalCertificates.MachineClass
import IntervalCertificates.MachineSearch

/- A relation, not a choice of representative, connects the predicate
   search to the ten-state transition table. Both inclusions for the
   earlier candidates matter when transferring rejection. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine
open scoped Classical

structure Matches (S : Search) (d : Fin 54) : Prop where
  self : Represents S.1 (diagonal d)
  sound : ∀ C, S.2 C → ∃ i, i ∈ occupied d ∧ Represents C i
  complete : ∀ i, i ∈ occupied d → ∃ C, S.2 C ∧ Represents C i

theorem matchesStart : Matches initialSearch 0 := by
  constructor
  · exact representsStart
  · exact fun _ h => False.elim h
  · intro i h
    change i ∈ ([] : List (Fin 25)) at h
    simp at h

variable {S : Search} {d : Fin 54}

theorem Matches.accepts (m : Matches S d) :
    winner S = Language.accepting (reduce d) := by
  rw [← scoreCheck]
  have e : (∀ C, S.2 C → ¬equal C) ↔ (occupied d).all
      (fun q => (pairSig q).testBit 0) = true := by
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      obtain ⟨C,k,u⟩ := m.complete i hi
      by_contra! z
      exact h C k (u.accepts.mpr (by simpa using z))
    · intro h C k u
      obtain ⟨i,hi,g⟩ := m.sound C k
      have a := h i hi
      change (pairSig i).testBit 0 = true at a
      rw [g.accepts.mp u] at a
      contradiction
  unfold winner score
  exact if_congr e rfl rfl

theorem Matches.next (m : Matches S d) (x : Fin 7) :
    Matches (extendSearch S x) (shift d x) := by
  constructor
  · rw [← (moveCheck d x).1]
    exact m.self.next _ _
  · rintro _ (⟨y,h,rfl⟩|⟨C,y,h,rfl⟩)
    · exact ⟨_,(occupiedShift _ _ _).mpr (.inl ⟨y,h,rfl⟩),m.self.next x y⟩
    · obtain ⟨i,hi,g⟩ := m.sound C h
      exact ⟨_,(occupiedShift _ _ _).mpr (.inr ⟨i,hi,y,rfl⟩),g.next x y⟩
  · intro i h
    rcases (occupiedShift d x i).mp h with ⟨y,k,rfl⟩|⟨q,hq,y,rfl⟩
    · exact ⟨_,.inl ⟨y,k,rfl⟩,m.self.next x y⟩
    · obtain ⟨C,k,g⟩ := m.complete q hq
      exact ⟨_,.inr ⟨C,y,k,rfl⟩,g.next x y⟩

def relation (S : Search) (q : Fin 10) : Prop :=
  ∃ d, Matches S d ∧ reduce d = q

theorem refines : Refines relation := by
  refine ⟨⟨0,matchesStart,rfl⟩,?_⟩
  rintro S _ ⟨d,h,rfl⟩
  exact ⟨h.accepts,fun x => ⟨_,h.next x,(moveCheck d x).2.2⟩⟩

/-- The number of support families from real slopes, for any word length. -/
theorem realCount (m : ℕ) :
    Fintype.card ↥(Set.range (supportsOf (m := m))) = Language.continuations m 0 :=
  countOfRefinement refines m

/-- No finite-comparison hypothesis remains in this recurrence. -/
theorem familyRecurrence (n : ℕ) :
    selectedCount (n+8) + 14 * selectedCount (n+5) =
      6 * selectedCount (n+7) + selectedCount (n+6) + 8 * selectedCount (n+3) :=
  recurrenceOfRefinement refines n

end IntervalCertificates.Pentagons.Automaton.Machine
