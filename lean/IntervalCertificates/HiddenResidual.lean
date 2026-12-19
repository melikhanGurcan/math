import IntervalCertificates.HiddenArrivals

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]

/-- A separate residual model. Each remaining path is either discarded
    or covered by a latent window of radius ε with an unknown real centre.
    Distinct paths have distinct indices even when their times agree. -/
def Can (t : I → ℝ) (ε : ℝ) (s : Finset I) (d h : ℕ) :=
  ∃ (b : Finset I) (c : Finset ℝ), b.card ≤ d ∧ c.card ≤ h ∧
    ∀ i ∈ s, i ∈ b ∨ ∃ x ∈ c, |t i - x| ≤ ε

def beyond (t : I → ℝ) (ε : ℝ) (s : Finset I) (i : I) :=
  s.filter fun j => t i + 2*ε < t j

variable {t : I → ℝ} {ε : ℝ} {s : Finset I} {i : I} {d h : ℕ}

omit [DecidableEq I] in
theorem empty : Can t ε ∅ d h :=
  ⟨∅,∅,by simp,by simp,by simp⟩

/-- A leftmost residual path is dropped or covered. In the latter
    case the entire covering window can slide to the right. -/
theorem step (hi : i ∈ s) (left : ∀ j ∈ s, t i ≤ t j) :
    Can t ε s d h ↔
      (0 < d ∧ Can t ε (s.erase i) (d-1) h) ∨
      (0 < h ∧ Can t ε (beyond t ε s i) d (h-1)) := by
  constructor
  · rintro ⟨b,c,u,v,all⟩
    rcases all i hi with drop|⟨x,hx,hp⟩
    · have := card_pos.mpr ⟨i,drop⟩
      refine Or.inl ⟨by omega,b.erase i,c,?_,v,?_⟩
      · rw [card_erase_of_mem drop]
        omega
      intro j hj
      obtain ⟨ne,e⟩ := mem_erase.mp hj
      exact (all j e).imp (fun r => mem_erase.mpr ⟨ne,r⟩) id
    have := card_pos.mpr ⟨x,hx⟩
    refine Or.inr ⟨by omega,b,c.erase x,u,?_,?_⟩
    · rw [card_erase_of_mem hx]
      omega
    intro j hj
    obtain ⟨e,gt⟩ := mem_filter.mp hj
    rcases all j e with drop|⟨y,hy,r⟩
    · exact Or.inl drop
    have ne : y ≠ x := by
      rintro rfl
      linarith [(abs_le.mp hp).1,(abs_le.mp r).2]
    exact Or.inr ⟨y,mem_erase.mpr ⟨ne,hy⟩,r⟩
  rintro (⟨pos,b,c,u,v,all⟩|⟨pos,b,c,u,v,all⟩)
  · refine ⟨insert i b,c,(card_insert_le ..).trans (by omega),v,?_⟩
    intro j hj
    by_cases eq : j = i
    · exact Or.inl (mem_insert.mpr (Or.inl eq))
    exact (all j (mem_erase.mpr ⟨eq,hj⟩)).imp (mem_insert_of_mem ·) id
  refine ⟨b,insert (t i + ε) c,u,(card_insert_le ..).trans (by omega),?_⟩
  intro j hj
  by_cases gt : t i + 2*ε < t j
  · rcases all j (mem_filter.mpr ⟨hj,gt⟩) with e|⟨x,hx,hp⟩
    · exact Or.inl e
    exact Or.inr ⟨x,mem_insert_of_mem hx,hp⟩
  exact Or.inr ⟨_,mem_insert_self ..,abs_le.mpr ⟨by linarith [left j hj],by linarith⟩⟩

omit [DecidableEq I] in
theorem strictlySmaller (nonneg : 0 ≤ ε) (hi : i ∈ s) :
    (beyond t ε s i).card < s.card := by
  apply card_lt_card
  refine ⟨filter_subset ..,fun h => ?_⟩
  have := (mem_filter.mp (h hi)).2
  linarith

def Apart (t : I → ℝ) (ε : ℝ) (p : Finset I) :=
  ∀ i ∈ p, ∀ j ∈ p, i ≠ j → 2*ε < |t i - t j|

theorem exclusion (w : Can t ε s d h) {p : Finset I}
    (sub : p ⊆ s) (apart : Apart t ε p) : p.card ≤ d+h := by
  classical
  obtain ⟨b,c,u,v,all⟩ := w
  have hits : ∀ i ∈ p \ b, ∃ x ∈ c, |t i - x| ≤ ε := by
    intro i hi
    obtain ⟨e,n⟩ := mem_sdiff.mp hi
    exact (all i (sub e)).resolve_left n
  choose! x hx hp using hits
  have inj : Set.InjOn x ↑(p \ b) := by
    intro i hi j hj e
    have a := abs_le.mp (hp i hi)
    have k := abs_le.mp (hp j hj)
    by_contra ne
    have g := apart i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 ne
    exact (not_le.mpr g) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have size := card_le_card_of_injOn x hx inj
  have pay : p.card ≤ (p \ b).card + b.card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro i hi
    by_cases r : i ∈ b
    · exact mem_union_right _ r
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,r⟩)
  omega

/-- Exact dual certificate in the absence of individual path loss. -/
theorem dual (nonneg : 0 ≤ ε) (s : Finset I) (h : ℕ) :
    Can t ε s 0 h ↔ ∀ p ⊆ s, Apart t ε p → p.card ≤ h := by
  refine ⟨fun w p a b => by simpa using exclusion w a b,?_⟩
  induction h generalizing s with
  | zero =>
    intro bound
    by_cases e : s = ∅
    · rw [e]
      exact empty
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    have q := bound {x} (singleton_subset_iff.mpr hx) (by simp [Apart])
    simp at q
  | succ h ih =>
    intro bound
    by_cases e : s = ∅
    · rw [e]
      exact empty
    obtain ⟨i,hi,left⟩ := exists_min_image s t (nonempty_iff_ne_empty.mpr e)
    apply (step hi left).mpr
    refine Or.inr ⟨by omega,ih _ ?_⟩
    intro p sub ap
    have far (j : I) (hj : j ∈ p) : t i + 2*ε < t j :=
      (mem_filter.mp (sub hj)).2
    have absent : i ∉ p := fun a => by linarith [far i a]
    have incl : insert i p ⊆ s := insert_subset hi (sub.trans (filter_subset ..))
    have pair : Apart t ε (insert i p) := by
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
      · exact (ne rfl).elim
      · exact (show 2*ε < -(t x - t y) by linarith [far y b]).trans_le (neg_le_abs _)
      · exact (show 2*ε < t x - t y by linarith [far x a]).trans_le (le_abs_self _)
      · exact ap x a y b ne
    have := bound _ incl pair
    rw [card_insert_of_notMem absent] at this
    omega

end
end IntervalCertificates.Acoustic.Hidden.Residual
