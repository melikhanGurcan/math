import IntervalCertificates.ClockRepairJump

/- Count failed batches, not all individual violated triples.
   The potential counts pairs with some cut still unsatisfied,
   including pairs which are not active at the current radius. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ}
variable {L U r y x : ℝ} {p q : I}

def increasing (A : Finset I) (s : I → ℝ) : Finset (I × I) :=
  (A ×ˢ A).filter fun z => s z.1 < s z.2

def pending (A : Finset I) (a b s w : I → ℝ) (r : ℝ) : Finset (I × I) := by
  classical
  exact (increasing A s).filter fun z => ¬ satisfies (cuts A a b s w z.1 z.2) r

def jump (A : Finset I) (a b s w : I → ℝ) (L r y : ℝ) : Prop :=
  ∃ x p q, activePair A a b s w L r x p q ∧ batch (cuts A a b s w p q) r y

theorem inOrder : (p,q) ∈ increasing A s ↔ p ∈ A ∧ q ∈ A ∧ s p < s q := by
  simp only [increasing,mem_filter,mem_product,and_assoc]

theorem inQueue : (p,q) ∈ pending A a b s w r ↔
    (p,q) ∈ increasing A s ∧ ¬ satisfies (cuts A a b s w p q) r := by
  classical
  exact mem_filter

theorem countIncreasing (A : Finset I) (s : I → ℝ) :
    2*(increasing A s).card + A.card ≤ A.card*A.card := by
  classical
  let B := increasing A s
  let C := B.image Prod.swap
  let D := A.image (fun i => (i,i))
  have flipped : ∀ x y, (x,y) ∈ C → (y,x) ∈ B := by
    intro x y m
    obtain ⟨⟨u,v⟩,mem,eq⟩ := mem_image.mp m
    change (v,u) = (x,y) at eq
    cases eq
    exact mem
  have dc : Disjoint B C := by
    refine disjoint_left.mpr ?_
    rintro ⟨u,v⟩ h k
    exact (inOrder.mp h).2.2.not_ge (inOrder.mp (flipped _ _ k)).2.2.le
  have dd : Disjoint (B ∪ C) D := by
    refine disjoint_left.mpr ?_
    intro z h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    rcases mem_union.mp h with f|f
    · exact (inOrder.mp f).2.2.false
    exact (inOrder.mp (flipped _ _ f)).2.2.false
  have sub : (B ∪ C) ∪ D ⊆ A ×ˢ A := by
    rintro ⟨i,j⟩ h
    rcases mem_union.mp h with o|d
    · rcases mem_union.mp o with g|g
      · exact (mem_filter.mp g).1
      obtain ⟨m,n,_⟩ := inOrder.mp (flipped _ _ g)
      exact mem_product.mpr ⟨n,m⟩
    obtain ⟨k,m,e⟩ := mem_image.mp d
    rw [← e]
    exact mem_product.mpr ⟨m,m⟩
  have h := card_le_card sub
  have ce : C.card = B.card := card_image_of_injective _ Prod.swap_injective
  have de : D.card = A.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  rw [card_union_of_disjoint dd,card_union_of_disjoint dc,ce,de,card_product,← two_mul] at h
  exact h

theorem pendingSubset (A : Finset I) (a b s w : I → ℝ) (r : ℝ) :
    pending A a b s w r ⊆ increasing A s := by
  rintro ⟨p,q⟩ h
  exact (inQueue.mp h).1

theorem pendingDecreases (hw : ∀ i ∈ A, 0 ≤ w i) (le : r ≤ y) :
    pending A a b s w y ⊆ pending A a b s w r := by
  rintro ⟨p,q⟩ h
  obtain ⟨mem,bad⟩ := inQueue.mp h
  obtain ⟨hp,hq,pq⟩ := inOrder.mp mem
  refine inQueue.mpr ⟨mem,fun ok => bad ?_⟩
  exact persist (L := 0) (U := 0) hw (fun _ _ c => cutLine hp hq pq c) ok le

theorem jumpReady (hw : ∀ i ∈ A, 0 ≤ w i) (start : ready A a b s w L U r)
    (step : jump A a b s w L r y) : r < y ∧ ready A a b s w L U y := by
  obtain ⟨x,p,q,h,g⟩ := step
  exact ⟨g.1,batchCertified start.1.1 (fun _ _ f => cutLine h.1 h.2.1 h.2.2.2.1 f) g,
    persist hw (fun _ _ c => endpointLine c) start.2 g.1.le⟩

theorem jumpDecreases (hw : ∀ i ∈ A, 0 ≤ w i) (step : jump A a b s w L r y) :
    (pending A a b s w y).card < (pending A a b s w r).card := by
  obtain ⟨x,p,q,h,g⟩ := step
  have mem := inOrder.mpr ⟨h.1,h.2.1,h.2.2.2.1⟩
  refine card_lt_card ((ssubset_iff_of_subset (pendingDecreases hw g.1.le)).mpr
    ⟨(p,q),inQueue.mpr ⟨mem,?_⟩,fun m => (inQueue.mp m).2 g.2.1⟩)
  have z := batchThreshold (L := 0) (U := 0) hw
    (fun _ _ f => cutLine h.1 h.2.1 h.2.2.2.1 f) g r
  exact fun ok => g.1.not_ge (z.mp ok)

/-- A pair may be active again. It cannot produce a second failed test
    if its entire batch has been enforced, even when pivots tie. -/
theorem noReturn (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (later : ready A a b s w L U y) (h : activePair A a b s w L y x p q)
    (old : satisfies (cuts A a b s w p q) r) (le : r ≤ y) :
    restored A a b s w L U y := by
  apply (pivotCriterion lu later.1.1 later.2 h).mpr
  exact persist (L := L) (U := U) hw
    (fun _ _ f => cutLine h.1 h.2.1 h.2.2.2.1 f) old le

theorem resolvePivot (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (bad : ¬ restored A a b s w L U r)
    (h : activePair A a b s w L r x p q) :
    (∃ d, cuts A a b s w p q d 0 ∧ 0 < d) ∨ ∃ y, batch (cuts A a b s w p q) r y := by
  exact resolveBatch (L := L) (U := U) hw (fun _ _ f => cutLine h.1 h.2.1 h.2.2.2.1 f)
    (bad ∘ (pivotCriterion lu start.1.1 start.2 h).mpr)

theorem progress (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) :
    restored A a b s w L U r ∨ blocked A a b s w L U ∨ ∃ y, jump A a b s w L r y := by
  by_cases good : restored A a b s w L U r
  · exact Or.inl good
  obtain ⟨x,p,q,_,h,_⟩ := failedPairExists lu start.1.1 start.2 good
  rcases resolvePivot lu hw start good h with ⟨d,c,pos⟩ | ⟨y,batch'⟩
  · exact Or.inr (Or.inl ⟨d,cutLine h.1 h.2.1 h.2.2.2.1 c,pos⟩)
  exact Or.inr (Or.inr ⟨y,x,p,q,h,batch'⟩)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
