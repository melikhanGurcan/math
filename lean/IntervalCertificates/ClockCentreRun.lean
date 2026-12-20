import IntervalCertificates.ClockCentre

/- Any still-failing middle slope may be chosen, independently of
   which pair or which violated comparison led to its discovery. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre

open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ}
variable {L U r y v : ℝ} {n : ℕ}

def step (A : Finset I) (a b s w : I → ℝ) (r y : ℝ) : Prop :=
  ∃ v, batch (family A a b s w v) r y

def run (A : Finset I) (a b s w : I → ℝ) : ℕ → ℝ → ℝ → Prop :=
  Nat.rec (motive := fun _ => ℝ → ℝ → Prop) (fun r y => r = y)
    (fun _ rest r y => ∃ t, step A a b s w r t ∧ rest t y)

def fixed (A : Finset I) (a b s w : I → ℝ) : Prop :=
  ∃ v d, family A a b s w v d 0 ∧ 0 < d

theorem fixedSound (lu : L ≤ U) (h : fixed A a b s w) :
    ∀ r, ¬ restored A a b s w L U r := by
  obtain ⟨_,d,c,hd⟩ := h
  exact blockedAll lu ⟨d,familyLine c,hd⟩

theorem resolveSlope (hw : ∀ i ∈ A, 0 ≤ w i) (m : v ∈ waiting A a b s w r) :
    (∃ d, family A a b s w v d 0 ∧ 0 < d) ∨ ∃ y, batch (family A a b s w v) r y :=
  resolveBatch (L := 0) (U := 0) hw (fun _ _ c => familyLine c) (memWaiting.mp m)

theorem stepReady (hw : ∀ i ∈ A, 0 ≤ w i) (start : ready A a b s w L U r)
    (h : step A a b s w r y) : r < y ∧ ready A a b s w L U y := by
  obtain ⟨_,bch⟩ := h
  exact ⟨bch.1,batchCertified start.1.1 (fun _ _ c => familyLine c) bch,
    persist hw (fun _ _ f => endpointLine f) start.2 bch.1.le⟩

theorem clearsSlope (hw : ∀ i ∈ A, 0 ≤ w i) (g : batch (family A a b s w v) r y) :
    v ∈ waiting A a b s w r ∧ ∀ t ≥ y, v ∉ waiting A a b s w t := by
  have h := batchThreshold (L := 0) (U := 0) hw (fun _ _ c => familyLine c) g
  exact ⟨memWaiting.mpr (fun ok => g.1.not_ge ((h r).mp ok)),
    fun t ht m => memWaiting.mp m ((h t).mpr ht)⟩

theorem stepDecreases (hw : ∀ i ∈ A, 0 ≤ w i) (h : step A a b s w r y) :
    (waiting A a b s w y).card < (waiting A a b s w r).card := by
  obtain ⟨v,g⟩ := h
  obtain ⟨before,after⟩ := clearsSlope hw g
  exact card_lt_card ((ssubset_iff_of_subset (waitingShrinks hw g.1.le)).mpr
    ⟨v,before,after y le_rfl⟩)

theorem accounting (hw : ∀ i ∈ A, 0 ≤ w i) (start : ready A a b s w L U r)
    (steps : run A a b s w n r y) :
    ready A a b s w L U y ∧ n + (waiting A a b s w y).card ≤ (waiting A a b s w r).card := by
  induction n generalizing r with
  | zero =>
    change r = y at steps
    subst r
    exact ⟨start,by rw [zero_add]⟩
  | succ n ih =>
    change ∃ t, step A a b s w r t ∧ run A a b s w n t y at steps
    obtain ⟨t,g,tail⟩ := steps
    obtain ⟨now,count⟩ := ih (stepReady hw start g).2 tail
    have dec := stepDecreases hw g
    exact ⟨now,by omega⟩

/-- At most g-2 failed middle-slope tests, including a terminal obstruction. -/
theorem linearBound (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (steps : run A a b s w n r y) :
    n ≤ (A.image s).card - 2 ∧
    (¬ restored A a b s w L U y → n+1 ≤ (A.image s).card - 2) := by
  obtain ⟨now,count⟩ := accounting hw start steps
  have h := count.trans (waitingBound A a b s w r)
  refine ⟨(Nat.le_add_right _ _).trans h,?_⟩
  intro fail
  exact (Nat.add_le_add_left (card_pos.mpr (waitingNonempty lu now fail)) n).trans h

theorem finish (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i) (start : ready A a b s w L U r)
    (budget : (waiting A a b s w r).card ≤ n) :
    ∃ k ≤ n, ∃ y, run A a b s w k r y ∧ (restored A a b s w L U y ∨ fixed A a b s w) := by
  induction n generalizing r with
  | zero =>
    have ok : restored A a b s w L U r := by
      by_contra h
      exact (card_pos.mpr (waitingNonempty lu start h)).not_ge budget
    exact ⟨0,le_rfl,r,rfl,Or.inl ok⟩
  | succ n ih =>
    by_cases ok : restored A a b s w L U r
    · exact ⟨0,Nat.zero_le _,r,rfl,Or.inl ok⟩
    obtain ⟨v,hv⟩ := waitingNonempty lu start ok
    rcases resolveSlope hw hv with terminal|⟨t,bt⟩
    · exact ⟨0,Nat.zero_le _,r,rfl,Or.inr ⟨v,terminal⟩⟩
    have g : step A a b s w r t := ⟨v,bt⟩
    have dec := stepDecreases hw g
    obtain ⟨k,hk,y,tail,answer⟩ := ih (stepReady hw start g).2 (by omega)
    refine ⟨k+1,Nat.succ_le_succ hk,y,?_,answer⟩
    change ∃ t, step A a b s w r t ∧ run A a b s w k t y
    exact ⟨t,g,tail⟩

/-- Start after the endpoint stage. At a finite optimum retain one
    attaining comparison and the complete interval of feasible radii. -/
theorem resolveAll (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) :
    ∃ n ≤ (A.image s).card - 2, ∃ y, run A a b s w n r y ∧
      ((certified A a b s w L U y ∧ (∀ t, restored A a b s w L U t ↔ y ≤ t)) ∨
       (fixed A a b s w ∧ n+1 ≤ (A.image s).card - 2 ∧ ∀ t, ¬ restored A a b s w L U t)) := by
  obtain ⟨k,hk,y,steps,ans⟩ := finish lu hw start (waitingBound A a b s w r)
  refine ⟨k,hk,y,steps,?_⟩
  rcases ans with fit|stuck
  · have cert := (accounting hw start steps).1.1
    exact Or.inl ⟨cert,certifiedFit lu hw cert fit⟩
  have never := fixedSound lu stuck
  exact Or.inr ⟨stuck,(linearBound lu hw start steps).2 (never y),never⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre
