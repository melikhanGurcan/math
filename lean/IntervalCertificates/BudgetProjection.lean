import IntervalCertificates.BudgetInstall

namespace IntervalCertificates.Acoustic.Budget.Schedule
open Finset
noncomputable section
variable {I : Type} [Fintype I] {g n N : ℕ} (s : Schedule I n N g)

theorem graphOf (j : Fin g) : Isolated.Graph n (statistics s.room j) := by
  classical
  let A := band s.room j
  let E := Fintype.equivFin ↥A
  let idx : I → ℕ := fun i => if h : i ∈ A then (E ⟨i,h⟩).val else 0
  let f : ℕ → Finset ℕ := fun k => if h : k < Fintype.card ↥A then
    let i := (E.symm ⟨k,h⟩).val
    {(s.first i).val,(s.last i).val}
    else ∅
  have lift (i : I) (hi : i ∈ A) :
      f (idx i) = {(s.first i).val,(s.last i).val} := by
    simp only [idx,dif_pos hi,f,dif_pos (E ⟨i,hi⟩).isLt,Fin.eta,Equiv.symm_apply_apply]
  have image : A.image idx = range A.card := by
    ext k
    rw [mem_range,← Fintype.card_coe]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      simp only [idx,dif_pos hi]
      exact (E ⟨i,hi⟩).isLt
    intro h
    obtain ⟨i,e⟩ := E.surjective ⟨k,h⟩
    exact mem_image.mpr ⟨i,i.property,by simp only [idx,dif_pos i.property,e]⟩
  have inj : Set.InjOn idx ↑A := by
    intro i hi k hk h
    have a : i ∈ A := hi
    have b : k ∈ A := hk
    simp only [idx,dif_pos a,dif_pos b] at h
    exact congrArg Subtype.val (E.injective (Fin.ext h))
  have keep (i : I) (hi : i ∈ A) :
      (edge s.room i).image Fin.val = f (idx i) := by
    rw [lift i hi]
    change (insert (s.first i) {s.last i} : Finset (Fin N)).image Fin.val = _
    rw [image_insert,image_singleton]
  have label (i : ℕ) (h : i < A.card) : ∃ u ∈ A, idx u = i :=
    mem_image.mp (image.symm ▸ mem_range.mpr h)
  obtain ⟨T,tm⟩ := maxPairs f (A.image idx)
  have p := transferPairs keep inj (maxMatching s.room j) tm
  have size := imageLabels keep
  rw [image] at size tm
  refine ⟨f,T,?_,?_,?_,size.symm,tm,p.symm⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := label i hi
    rw [lift u hu]
    exact card_pair (show (s.first u).val ≠ (s.last u).val from ne_of_lt (s.order u))
  · intro i hi k hk eq
    obtain ⟨u,hu,rfl⟩ := label i hi
    obtain ⟨v,hv,rfl⟩ := label k hk
    rw [lift u hu,lift v hv] at eq
    have a := s.order u
    have b := s.order v
    have l : (s.first u).val ∈ ({(s.first v).val,(s.last v).val} : Finset ℕ) :=
      eq ▸ mem_insert_self ..
    have r : (s.last u).val ∈ ({(s.first v).val,(s.last v).val} : Finset ℕ) :=
      eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at l r
    have e : u = v := s.simple _ _ ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      (Fin.ext (by omega)) (Fin.ext (by omega))
    exact congrArg idx e
  · intro b hb
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hb
    obtain ⟨u,hu,rfl⟩ := label i (mem_range.mp hi)
    rw [lift u hu] at h
    simp only [mem_insert,mem_singleton] at h
    apply mem_range.mpr
    have := s.order u
    have := s.ordinary u
    omega

variable [DecidableEq I]

/-- Project any physical schedule back to a list of graph summaries. -/
theorem project (d f : Bool → ℕ) :
    Isolated.Realizes n N (Fintype.card I) (cap d) (cap f) (Feasible s.room d f) := by
  let a (i : ℕ) := if h : i < g then statistics s.room ⟨i,h⟩ else ⟨0,0,0⟩
  refine ⟨g,a,s.hg,?_,?_,?_⟩
  · intro i hi
    simp only [a,dif_pos hi]
    exact s.graphOf _
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [a,dif_pos (Fin.isLt _)]
    change (∑ j : Fin g, (univ.filter fun i : I => s.tag i = j).card) = _
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  · intro q
    rw [s.exactCounts]
    constructor
    · rintro ⟨i,hi,h⟩
      simp only [a,dif_pos hi] at h
      exact ⟨⟨i,hi⟩,h⟩
    rintro ⟨j,h⟩
    refine ⟨_,j.isLt,?_⟩
    simp only [a,dif_pos j.isLt]
    exact h

end
end IntervalCertificates.Acoustic.Budget.Schedule
