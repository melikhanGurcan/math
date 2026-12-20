import IntervalCertificates.GroupCutSparse

/- No compulsory edges. Once a smaller label is available, a single
   charged block can delete all missing labels above the desired pivot.
   Leading singleton blocks remove any remaining smaller labels at no cost. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section
open scoped Classical

variable {V R A U : Finset ℕ} {i h j : ℕ} {E : Edges}

theorem freeStep (r : Reach ∅ V j U h) (ne : U.Nonempty)
    (sub : A ⊆ U) (hit : U.min' ne ∈ A) (charge : A.card / 2 ≤ h) :
    Reach ∅ V j (U \ A) (h - A.card / 2) := by
  apply Reach.descend r ne
  exact mem_filter.mpr ⟨mem_powerset.mpr sub,⟨hit,sub,by simp⟩,charge⟩

theorem removeLeading (hi : i ∈ R) (first : ∀ x ∈ R, i ≤ x)
    (r : Reach ∅ V j U h) (sub : R ⊆ U) (agree : ∀ x ∈ U, i ≤ x → x ∈ R) :
    Reach ∅ V j R h := by
  suffices ∀ k : ℕ, ∀ T : Finset ℕ, T.card ≤ k → Reach ∅ V j T h →
      R ⊆ T → (∀ x ∈ T, i ≤ x → x ∈ R) → Reach ∅ V j R h from
    this U.card U le_rfl r sub agree
  intro k
  induction k with
  | zero =>
    intro T b _ s _
    have := card_pos.mpr (show T.Nonempty from ⟨i,s hi⟩)
    omega
  | succ k ih =>
    intro T b u s a
    have ne : T.Nonempty := ⟨i,s hi⟩
    let x := T.min' ne
    have hx : x ∈ T := T.min'_mem ne
    by_cases low : x < i
    · have m : ({x} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr hx
      have d := freeStep u ne m (mem_singleton_self x) (by simp)
      simp only [card_singleton, Nat.reduceDiv, Nat.sub_zero] at d
      apply ih (T \ {x}) _ d _ _
      · rw [card_sdiff_of_subset m,card_singleton]
        omega
      · intro y hy
        exact mem_sdiff.mpr ⟨s hy,fun z => (lt_of_lt_of_le low (first y hy)).ne
          (mem_singleton.mp z).symm⟩
      · intro y hy
        exact a y (mem_sdiff.mp hy).1
    · have eq : T = R := Subset.antisymm
        (fun y hy => a y hy (le_trans (not_lt.mp low) (T.min'_le y hy))) s
      exact eq ▸ u

/-- A state retaining a global minimum can only have been initialized. -/
theorem minimumRoot (r : Reach E V j R h) (hi : i ∈ R) (first : ∀ x ∈ V, i ≤ x) :
    (V \ R).card + h ≤ j := by
  cases r with
  | root _ b => exact b
  | @descend T h A u ne pick =>
    obtain ⟨_,cut,_⟩ := mem_filter.mp pick
    obtain ⟨insideT,out⟩ := mem_sdiff.mp hi
    have eq := le_antisymm (T.min'_le i insideT) (first _ ((invariant u).sub (T.min'_mem ne)))
    exact (out (eq ▸ cut.anchor)).elim

theorem emptyReach (sub : R ⊆ V) (hi : i ∈ R) (first : ∀ x ∈ R, i ≤ x) :
    Reach ∅ V j R h ↔ h ≤ j ∧ (higher V R i).card + 2*h ≤ 2*j ∧
      ((∀ x ∈ V, i ≤ x) → (V \ R).card + h ≤ j) := by
  constructor
  · intro r
    exact ⟨(invariant r).limit,(invariant r).gaps i hi,minimumRoot r hi⟩
  · rintro ⟨_,budget,root⟩
    by_cases lo : ∀ x ∈ V, i ≤ x
    · exact Reach.root sub (root lo)
    have ne : V.Nonempty := ⟨i,sub hi⟩
    let p := V.min' ne
    have hp : p ∈ V := V.min'_mem ne
    have small : p < i := by
      by_contra no
      exact lo fun x hx => (not_lt.mp no).trans (V.min'_le x hx)
    let A := insert p (higher V R i)
    have size : A.card = (higher V R i).card + 1 := by
      apply card_insert_of_notMem
      exact fun m => (lt_asymm small (mem_filter.mp m).2)
    have allowed : A ⊆ V :=
      insert_subset hp ((filter_subset _ _).trans sdiff_subset)
    have seed : Reach ∅ V j V (h + A.card/2) := by
      apply Reach.root (Subset.refl _)
      simp only [sdiff_self, bot_eq_empty, card_empty]
      omega
    have d := freeStep seed ne allowed (mem_insert_self _ _) (by omega)
    rw [Nat.add_sub_cancel] at d
    apply removeLeading hi first d
    · intro x hx
      refine mem_sdiff.mpr ⟨sub hx,?_⟩
      intro ha
      rcases mem_insert.mp ha with eq | e
      · exact (lt_of_lt_of_le small (first x hx)).ne eq.symm
      · exact (mem_sdiff.mp (mem_filter.mp e).1).2 hx
    · intro x hx ge
      obtain ⟨xv,out⟩ := mem_sdiff.mp hx
      by_contra absent
      have lt := lt_of_le_of_ne ge (fun eq => absent (eq ▸ hi))
      exact out (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xv,absent⟩,lt⟩))

/-- Deleting compulsory edges only increases the set of trials. -/
theorem weakenReach {F : Edges} (sub : F ⊆ E) (r : Reach E V j R h) : Reach F V j R h := by
  induction r with
  | root s b => exact Reach.root s b
  | @descend T h A _ ne pick ih =>
    obtain ⟨a,c,k⟩ := mem_filter.mp pick
    exact Reach.descend ih ne
      (mem_filter.mpr ⟨a,⟨c.anchor,c.sub,fun e he => c.respects e (sub he)⟩,k⟩)

theorem weakenTrial {F : Edges} {t : Trial} (sub : F ⊆ E)
    (ok : Eligible E V j t) : Eligible F V j t := by
  obtain ⟨r,ne,pick⟩ := ok
  obtain ⟨a,c,k⟩ := mem_filter.mp pick
  exact ⟨weakenReach sub r,ne,
    mem_filter.mpr ⟨a,⟨c.anchor,c.sub,fun e he => c.respects e (sub he)⟩,k⟩⟩

end
end IntervalCertificates.Acoustic.Capacity.Cut
