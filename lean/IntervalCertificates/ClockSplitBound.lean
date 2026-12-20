import IntervalCertificates.ClockSplitPolicy

/- The simultaneous rule pays for both batches, then moves just once.
   Any later failure consumes a new pivot speed and a new middle slope. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
open Finset Stair
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r x y d t : ℝ}
variable {p q : I} {n : ℕ}

theorem chosenFails (lu : L ≤ U) (start : ready A a b s w L U r)
    (bad : ¬ restored A a b s w L U r) (h : activePair A a b s w L r x p q) :
    pick A a b s w r p q ∈ waiting A a b s w r := by
  apply memWaiting.mpr
  unfold pick
  split
  · next fail =>
      obtain ⟨u,hu,l,e⟩ := fail
      exact fun ok => e.not_ge (ok _ _
        ⟨u,hu,p,h.1,q,h.2.1,rfl,l,h.2.2.2.1,Or.inl rfl,rfl⟩)
  next pass =>
    intro ok
    apply bad
    apply (pivotCriterion lu start.1.1 start.2 h).mpr
    rintro _ _ ⟨u,hu,(⟨lt,rfl,rfl⟩|⟨lt,rfl,rfl⟩)⟩
    · exact le_of_not_gt (fun e => pass ⟨u,hu,lt,e⟩)
    exact ok _ _ ⟨p,h.1,q,h.2.1,u,hu,rfl,h.2.2.2.1,lt,Or.inr rfl,rfl⟩

theorem combinedLine (h : activePair A a b s w L r x p q)
    (c : tests .both (cuts A a b s w p q) (family A a b s w (pick A a b s w r p q)) d t) :
    line A a b s w L U d t := by
  rcases c with c|c
  · exact cutLine h.1 h.2.1 h.2.2.2.1 c
  exact familyLine c

theorem bothDecrease (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (step : move .both A a b s w L r y) :
    ready A a b s w L U y ∧
    (future A a b s w L U y).card < (future A a b s w L U r).card ∧
    (waiting A a b s w y).card < (waiting A a b s w r).card := by
  classical
  obtain ⟨x,p,q,h,g⟩ := step
  have cert : certified A a b s w L U y :=
    batchCertified start.1.1 (fun _ _ c => combinedLine h c) g
  have bad : ¬ restored A a b s w L U r :=
    fun fit => g.1.not_ge (certifiedBound lu cert fit)
  refine ⟨⟨cert,persist hw (fun _ _ c => endpointLine c) start.2 g.1.le⟩,?_,?_⟩
  · have mem : speed s w p q ∈ speeds A s w :=
      mem_image.mpr ⟨(p,q),inOrder.mpr ⟨h.1,h.2.1,h.2.2.2.1⟩,rfl⟩
    have sub : future A a b s w L U y ⊆ future A a b s w L U r := by
      intro v hv
      obtain ⟨m,t,le,rest⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨m,t,g.1.le.trans le,rest⟩
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨speed s w p q,mem_filter.mpr ⟨mem,r,le_rfl,start,bad,x,p,q,h,rfl⟩,?_⟩)
    intro later
    obtain ⟨_,t,le,now,fail,z,i,j,next,eq⟩ := mem_filter.mp later
    have ok : satisfies (cuts A a b s w p q) t :=
      persist (L := L) (U := U) hw (fun _ _ c => cutLine h.1 h.2.1 h.2.2.2.1 c)
        (fun d t c => g.2.1 d t (Or.inl c)) le
    exact (speedDrops lu h next (g.1.trans_le le) now ok fail).ne eq.symm
  exact card_lt_card ((ssubset_iff_of_subset (waitingShrinks hw g.1.le)).mpr
    ⟨_,chosenFails lu start bad h,fun later =>
      memWaiting.mp later (fun d t c => g.2.1 d t (Or.inr c))⟩)

def fuel (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) : ℕ :=
  min (future A a b s w L U r).card (waiting A a b s w r).card

def budget (A : Finset I) (s w : I → ℝ) : ℕ :=
  min (speeds A s w).card ((A.image s).card-2)

theorem fuelBound (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) :
    fuel A a b s w L U r ≤ budget A s w :=
  min_le_min (futureBound A a b s w L U r) (waitingBound A a b s w r)

theorem failureCost (lu : L ≤ U) (start : ready A a b s w L U r)
    (bad : ¬ restored A a b s w L U r) : 0 < fuel A a b s w L U r :=
  lt_min (rateRemains lu start bad) (card_pos.mpr (waitingNonempty lu start bad))

theorem accountingBoth (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (steps : route (move .both A a b s w L) n r y) :
    ready A a b s w L U y ∧ n + fuel A a b s w L U y ≤ fuel A a b s w L U r := by
  induction n generalizing r with
  | zero =>
    change r = y at steps
    subst r
    exact ⟨start,by rw [zero_add]⟩
  | succ n ih =>
    change ∃ t, move .both A a b s w L r t ∧ route (move .both A a b s w L) n t y at steps
    obtain ⟨t,one,rest⟩ := steps
    obtain ⟨now,e,f⟩ := bothDecrease lu hw start one
    obtain ⟨last,lim⟩ := ih now rest
    unfold fuel at lim ⊢
    exact ⟨last,by omega⟩

/-- Count strict moves, reserving one extra batch if the last scan fails. -/
theorem bound (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (steps : route (move .both A a b s w L) n r y) :
    n ≤ budget A s w ∧ (¬ restored A a b s w L U y → n+1 ≤ budget A s w) := by
  obtain ⟨now,lim⟩ := accountingBoth lu hw start steps
  have le := lim.trans (fuelBound A a b s w L U r)
  exact ⟨(Nat.le_add_right _ _).trans le,fun bad =>
    (Nat.add_le_add_left (failureCost lu now bad) n).trans le⟩

theorem advance (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (bad : ¬ restored A a b s w L U r) :
    blocked A a b s w L U ∨ ∃ y, move .both A a b s w L r y := by
  obtain ⟨x,p,q,_,h,fail⟩ := failedPairExists lu start.1.1 start.2 bad
  have f : ¬ satisfies (tests .both (cuts A a b s w p q)
      (family A a b s w (pick A a b s w r p q))) r :=
    fun ok => fail (fun d t c => ok d t (Or.inl c))
  rcases resolveBatch hw (fun _ _ c => combinedLine (U := U) h c) f with stuck|⟨y,g⟩
  · obtain ⟨d,c,e⟩ := stuck
    exact Or.inl ⟨d,combinedLine h c,e⟩
  exact Or.inr ⟨y,x,p,q,h,g⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
