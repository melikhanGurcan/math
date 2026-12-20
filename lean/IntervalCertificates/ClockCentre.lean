import IntervalCertificates.ClockRepairJump

/- Group every strictly ordered triple by its middle slope, across
   all rows having that slope and including both orientations. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre

open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ}
variable {L U r y x d t v : ℝ} {p q : I}

def family (A : Finset I) (a b s w : I → ℝ) (v d t : ℝ) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, s j = v ∧ s i < s j ∧ s j < s k ∧
    (d = upper a b s i j k ∨ d = lower a b s i j k) ∧ t = rate s w i j k

def waiting (A : Finset I) (a b s w : I → ℝ) (r : ℝ) : Finset ℝ := by
  classical
  exact (A.image s).filter fun v => ¬ satisfies (family A a b s w v) r

theorem familyLine (h : family A a b s w v d t) : line A a b s w L U d t := by
  obtain ⟨i,hi,j,hj,k,hk,_,data⟩ := h
  exact Or.inr (Or.inr ⟨i,hi,j,hj,k,hk,data⟩)

theorem fromPivot (h : activePair A a b s w L r x p q)
    (c : cuts A a b s w p q d t) :
    family A a b s w (s p) d t ∨ family A a b s w (s q) d t := by
  obtain ⟨hp,hq,_,pq,_⟩ := h
  obtain ⟨i,hi,(⟨ip,up,eq⟩|⟨qi,lo,eq⟩)⟩ := c
  · exact Or.inl ⟨i,hi,p,hp,q,hq,rfl,ip,pq,Or.inl up,eq⟩
  exact Or.inr ⟨p,hp,q,hq,i,hi,rfl,pq,qi,Or.inr lo,eq⟩

/-- Every failed family has a slope strictly between two input slopes. -/
theorem interiorSlope (bad : ¬ satisfies (family A a b s w v) r) :
    v ∈ A.image s ∧ (∃ u ∈ A.image s, u < v) ∧ ∃ u ∈ A.image s, v < u := by
  unfold satisfies at bad
  push_neg at bad
  obtain ⟨_,_,⟨i,hi,j,hj,k,hk,rfl,ij,jk,_⟩,_⟩ := bad
  exact ⟨mem_image_of_mem s hj,⟨_,mem_image_of_mem s hi,ij⟩,_,mem_image_of_mem s hk,jk⟩

theorem memWaiting : v ∈ waiting A a b s w r ↔ ¬ satisfies (family A a b s w v) r := by
  classical
  exact ⟨fun m => (mem_filter.mp m).2,fun h => mem_filter.mpr ⟨(interiorSlope h).1,h⟩⟩

theorem selectSlope (lu : L ≤ U) (start : ready A a b s w L U r)
    (h : activePair A a b s w L r x p q) (bad : ¬ restored A a b s w L U r) :
    s p ∈ waiting A a b s w r ∨ s q ∈ waiting A a b s w r := by
  by_contra! out
  apply bad
  apply (pivotCriterion lu start.1.1 start.2 h).mpr
  intro d t c
  by_contra! gt
  rcases fromPivot h c with f|f
  · exact out.1 (memWaiting.mpr (fun ok => gt.not_ge (ok d t f)))
  exact out.2 (memWaiting.mpr (fun ok => gt.not_ge (ok d t f)))

theorem waitingNonempty (lu : L ≤ U) (start : ready A a b s w L U r)
    (bad : ¬ restored A a b s w L U r) : (waiting A a b s w r).Nonempty := by
  obtain ⟨x,p,q,_,h,_⟩ := failedPairExists lu start.1.1 start.2 bad
  rcases selectSlope lu start h bad with m|m <;> exact ⟨_,m⟩

/-- Natural subtraction includes the empty and one-slope cases. -/
theorem waitingBound (A : Finset I) (a b s w : I → ℝ) (r : ℝ) :
    (waiting A a b s w r).card ≤ (A.image s).card - 2 := by
  classical
  let V := A.image s
  let W := waiting A a b s w r
  by_cases empty : W = ∅
  · change W.card ≤ _
    rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨v,m⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨mv,⟨l,ml,lv⟩,⟨u,mu,vu⟩⟩ := interiorSlope (memWaiting.mp m)
  obtain ⟨p,mp,lo⟩ := exists_min_image V id ⟨v,mv⟩
  obtain ⟨q,mq,hi⟩ := exists_max_image V id ⟨v,mv⟩
  have pq : p < q := lt_of_le_of_lt (lo l ml) ((lv.trans vu).trans_le (hi u mu))
  have np : p ∉ W := by
    intro pm
    obtain ⟨_,⟨x,hx,lt⟩,_⟩ := interiorSlope (memWaiting.mp pm)
    exact lt.not_ge (lo x hx)
  have nq : q ∉ insert p W := by
    intro qm
    rcases mem_insert.mp qm with eq|qm
    · exact pq.ne eq.symm
    obtain ⟨_,_,⟨x,hx,lt⟩⟩ := interiorSlope (memWaiting.mp qm)
    exact lt.not_ge (hi x hx)
  have sub : insert q (insert p W) ⊆ V := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mq
    rcases mem_insert.mp hz with rfl|hz
    · exact mp
    exact (interiorSlope (memWaiting.mp hz)).1
  have bound := card_le_card sub
  rw [card_insert_of_notMem nq,card_insert_of_notMem np] at bound
  exact Nat.le_sub_of_add_le bound

theorem waitingShrinks (hw : ∀ i ∈ A, 0 ≤ w i) (le : r ≤ y) :
    waiting A a b s w y ⊆ waiting A a b s w r := by
  intro v m
  refine memWaiting.mpr (fun ok => (memWaiting.mp m) ?_)
  exact persist (L := 0) (U := 0) hw (fun _ _ f => familyLine f) ok le

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre
