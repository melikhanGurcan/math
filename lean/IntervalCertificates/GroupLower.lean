import IntervalCertificates.GroupBarrier

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

def Realized (n N M D F g : ℕ) (K : ℕ → Prop) :=
  ∃ a, (∀ i < g, Graph n (a i)) ∧
    (∑ i ∈ range g, (a i).m) = M ∧
    ∀ q, Counts g N M D F a q ↔ K q

def room (M D Q b : ℕ) := if M = D+b then Q else b

/-- Hypotheses from extremal graph theory. They are explicit to
    keep the reduction independent of a particular matching theorem. -/
structure Bound (n t k U Q : ℕ) : Prop where
  narrow : ∀ a, Graph n a → a.v < t → a.m ≤ U
  wide : ∀ a, Graph n a → t ≤ a.v → a.ν ≤ k → a.m ≤ Q
  basic : 0 < k → n ≤ Q+1
  dominates : Q ≤ U
  long : t ≤ U+1

variable {n N M D F r g Q U k : ℕ} {x m : ℕ → ℕ}

theorem lower (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M)
    (hk : k = N-F-barrier N M F D r x m-1)
    (ext : Bound n (N-F-D) k U Q)
    (ok : Realized n N M D F g (Desired r D x m)) :
    r ≤ g ∧ M ≤ (∑ i ∈ range r, room M D Q (m i)) + (g-r)*U := by
  classical
  obtain ⟨a,gr,total,eq⟩ := ok
  have ends := endsDesired t D
  rw [← show Counts g N M D F a = Desired r D x m from
    funext fun q => propext (eq q)] at ends
  let H := barrier N M F D r x m
  have control (i : ℕ) (h : i < g) :
      (a i).m ≤ U ∧ (H ≤ (a i).m+D → N-F-D ≤ (a i).v → (a i).m ≤ Q) := by
    have cost : (a i).m ≤ M := by
      rw [← total]
      exact single_le_sum (f := fun j => (a j).m) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr h)
    have v := t.nonempty
    have z := t.hi (r-1) (by omega)
    have xz := t.ordered (r-1) (by omega)
    have ex : H ≤ M ∧ H ≤ N-F ∧ (H < N-F → M < N-F) := by
      unfold H barrier
      split <;> omega
    have no : ¬Fits N M D F (a i) H := fun l =>
      hole t cap ((eq H).mp ⟨i,h,l⟩)
    exact individual (gr i h) cost hk ex.1 ex.2.1 ex.2.2 no
      (ext.narrow _ (gr i h)) (ext.wide _ (gr i h)) ext.basic ext.dominates ext.long
  have choice (i : ℕ) : ∃ j, i < r → j < g ∧
      D+m i = min M ((a j).m + D) ∧ (a j).m ≤ room M D Q (m i) := by
    by_cases h : i < r
    · obtain ⟨j,hj,fit,en⟩ := endForm ends h
      refine ⟨j,fun _ => ⟨hj,en,?_⟩⟩
      unfold room
      split
      · apply (control j hj).2
        · have b := t.nonempty
          have y := t.ordered (r-1) (by omega)
          have w := cap (r-1) (by omega)
          unfold H barrier
          split <;> omega
        unfold Fits Admitted at fit
        dsimp at fit
        omega
      omega
    exact ⟨0,fun l => False.elim (h l)⟩
  choose j hj using choice
  have sub : (range r).image j ⊆ range g := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (hj i (mem_range.mp hi)).1
  have inj : Set.InjOn j ↑(range r) := by
    intro i hi l hl he
    have p := mem_range.mp hi
    have q := mem_range.mp hl
    have e := (hj i p).2.1
    rw [he,← (hj l q).2.1] at e
    rcases lt_trichotomy i l with h|h|h
    · exact False.elim ((ends.2 i l h q).ne e)
    · exact h
    exact False.elim ((ends.2 l i h p).ne e.symm)
  have card : ((range r).image j).card = r := (card_image_of_injOn inj).trans (card_range r)
  have l := card_le_card sub
  rw [card,card_range] at l
  refine ⟨l,?_⟩
  have paid : (∑ i ∈ (range r).image j, (a i).m) ≤ ∑ i ∈ range r, room M D Q (m i) := by
    rw [sum_image inj]
    exact sum_le_sum fun i hi => (hj i (mem_range.mp hi)).2.2
  have rest : (∑ i ∈ range g \ (range r).image j, (a i).m) ≤ (g-r)*U := by
    calc
      _ ≤ ∑ _i ∈ range g \ (range r).image j, U := by
        exact sum_le_sum fun i hi => (control i (mem_range.mp (mem_sdiff.mp hi).1)).1
      _ = _ := by rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card,card_range]
  apply le_trans total.ge
  rw [← sum_sdiff sub, add_comm]
  exact Nat.add_le_add paid rest

end IntervalCertificates.Acoustic.Capacity
