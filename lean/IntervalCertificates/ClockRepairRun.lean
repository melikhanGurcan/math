import IntervalCertificates.ClockRepairSpeed

/- A run counts only completed pivot jumps. A final impossible batch
   also consumes a distinct normalized rate. The endpoint phase is separate. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r y : ℝ} {n : ℕ}

def path (A : Finset I) (a b s w : I → ℝ) (L : ℝ) : ℕ → ℝ → ℝ → Prop :=
  Nat.rec (motive := fun _ => ℝ → ℝ → Prop)
    (fun r y => r = y)
    (fun _ shorter r y => ∃ t, jump A a b s w L r t ∧ shorter t y)

def finalBlock (A : Finset I) (a b s w : I → ℝ) (L r : ℝ) : Prop :=
  ∃ x p q, activePair A a b s w L r x p q ∧ ∃ d, cuts A a b s w p q d 0 ∧ 0 < d

theorem finalBlockSound (U : ℝ) (h : finalBlock A a b s w L r) :
    blocked A a b s w L U := by
  obtain ⟨_,_,_,p,d,c,pos⟩ := h
  exact ⟨d,cutLine p.1 p.2.1 p.2.2.2.1 c,pos⟩

theorem rateRemains (lu : L ≤ U) (start : ready A a b s w L U r)
    (bad : ¬ restored A a b s w L U r) :
    0 < (future A a b s w L U r).card := by
  classical
  obtain ⟨x,p,q,_,h,_⟩ := failedPairExists lu start.1.1 start.2 bad
  have m : speed s w p q ∈ speeds A s w :=
    mem_image.mpr ⟨(p,q),inOrder.mpr ⟨h.1,h.2.1,h.2.2.2.1⟩,rfl⟩
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨m,r,le_rfl,start,bad,x,p,q,h,rfl⟩⟩

theorem pathBound (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (steps : path A a b s w L n r y) :
    ready A a b s w L U y ∧
    n + (future A a b s w L U y).card ≤ (future A a b s w L U r).card := by
  induction n generalizing r with
  | zero =>
    change r = y at steps
    subst r
    exact ⟨start,by rw [zero_add]⟩
  | succ n ih =>
    change ∃ t, jump A a b s w L r t ∧ path A a b s w L n t y at steps
    obtain ⟨t,j,rest⟩ := steps
    obtain ⟨endReady,count⟩ := ih (jumpReady hw start j).2 rest
    have dec := futureDrops lu hw start j
    exact ⟨endReady,by omega⟩

/-- For every choice of pivots the number of jumps is bounded by the
    distinct speeds. If the final point fails, at least one rate remains
    for its failed comparison batch. -/
theorem runBound (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (steps : path A a b s w L n r y) :
    n ≤ (speeds A s w).card ∧
      (¬ restored A a b s w L U y → n+1 ≤ (speeds A s w).card) := by
  obtain ⟨now,limit⟩ := pathBound lu hw start steps
  have h := limit.trans (futureBound A a b s w L U r)
  constructor
  · exact (Nat.le_add_right _ _).trans h
  intro bad
  exact (Nat.add_le_add_left (rateRemains lu now bad) n).trans h

theorem finishIn (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (fuel : (future A a b s w L U r).card ≤ n) :
    ∃ k ≤ n, ∃ y, path A a b s w L k r y ∧
      (restored A a b s w L U y ∨ finalBlock A a b s w L y) := by
  induction n generalizing r with
  | zero =>
    have good : restored A a b s w L U r := by
      by_contra bad
      exact (rateRemains lu start bad).not_ge fuel
    exact ⟨0,le_rfl,r,rfl,Or.inl good⟩
  | succ n ih =>
    by_cases good : restored A a b s w L U r
    · exact ⟨0,Nat.zero_le _,r,rfl,Or.inl good⟩
    obtain ⟨x,p,q,_,h,_⟩ := failedPairExists lu start.1.1 start.2 good
    rcases resolvePivot lu hw start good h with fixed | ⟨t,bt⟩
    · exact ⟨0,Nat.zero_le _,r,rfl,Or.inr ⟨x,p,q,h,fixed⟩⟩
    have j : jump A a b s w L r t := ⟨x,p,q,h,bt⟩
    have dec := futureDrops lu hw start j
    obtain ⟨k,hk,y,tail,ans⟩ := ih (jumpReady hw start j).2 (by omega)
    refine ⟨k+1,Nat.succ_le_succ hk,y,?_,ans⟩
    change ∃ v, jump A a b s w L r v ∧ path A a b s w L k v y
    exact ⟨t,j,tail⟩

/-- From the endpoint batch through the last pivot, obtain either an
    actual permanent comparison or an attaining line and a feasible point.
    The attained value characterizes the entire feasible half-line. -/
theorem runComplete (A : Finset I) (a b s w : I → ℝ) (lu : L ≤ U)
    (hw : ∀ i ∈ A, 0 ≤ w i) :
    (∃ d, endpoints A a b s w L U d 0 ∧ 0 < d) ∨
    ∃ r, ready A a b s w L U r ∧ (r = 0 ∨ batch (endpoints A a b s w L U) 0 r) ∧
      ∃ n ≤ (speeds A s w).card, ∃ y, path A a b s w L n r y ∧
        ((certified A a b s w L U y ∧ (∀ v, restored A a b s w L U v ↔ y ≤ v)) ∨
         (finalBlock A a b s w L y ∧ n+1 ≤ (speeds A s w).card ∧
          ∀ v, ¬ restored A a b s w L U v)) := by
  by_cases fixed : ∃ d, endpoints A a b s w L U d 0 ∧ 0 < d
  · exact Or.inl fixed
  have firstStage : ∃ r, ready A a b s w L U r ∧
      (r = 0 ∨ batch (endpoints A a b s w L U) 0 r) := by
    by_cases edgeOk : satisfies (endpoints A a b s w L U) 0
    · exact ⟨0,⟨zeroCertified A a b s w L U,edgeOk⟩,Or.inl rfl⟩
    obtain ⟨y,h⟩ := (resolveBatch hw (fun _ _ c => endpointLine c) edgeOk).resolve_left fixed
    exact ⟨y,⟨batchCertified le_rfl (fun _ _ c => endpointLine c) h,h.2.1⟩,Or.inr h⟩
  obtain ⟨r,start,e⟩ := firstStage
  obtain ⟨k,hk,y,steps,ans⟩ := finishIn lu hw start (futureBound A a b s w L U r)
  refine Or.inr ⟨r,start,e,k,hk,y,steps,?_⟩
  rcases ans with fit|stuck
  · have cert := (pathBound lu hw start steps).1.1
    exact Or.inl ⟨cert,certifiedFit lu hw cert fit⟩
  have never := blockedAll lu (finalBlockSound U stuck)
  exact Or.inr ⟨stuck,(runBound lu hw start steps).2 (never y),never⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
