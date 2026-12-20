import IntervalCertificates.ClockRepairPass

/- A failed pivot has a normalized rate. After solving its batch,
   every pivot at every later failure has strictly smaller rate. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ}
variable {L U r y x z : ℝ} {p q i j : I}

def speed (s w : I → ℝ) (p q : I) : ℝ := (w p+w q)/(s q-s p)

def speeds (A : Finset I) (s w : I → ℝ) : Finset ℝ :=
  (increasing A s).image fun e => speed s w e.1 e.2

theorem speedsBound (A : Finset I) (s w : I → ℝ) :
    (speeds A s w).card ≤ (increasing A s).card := card_image_le

/-- The secant between two failed clocks separates their normalized rates.
    The earlier pair need not have been chosen by any tie-breaking rule. -/
theorem speedSecant (lu : L ≤ U)
    (old : activePair A a b s w L r x p q) (next : activePair A a b s w L y z i j)
    (lt : r < y) (now : ready A a b s w L U y)
    (ok : satisfies (cuts A a b s w p q) y) (bad : ¬ restored A a b s w L U y) :
    speed s w i j ≤ (x-z)/(y-r) ∧ (x-z)/(y-r) < speed s w p q := by
  obtain ⟨hp,hq,f,pq,ep⟩ := old
  obtain ⟨hi,hj,g,ij,ei⟩ := next
  have strict : a p-w p*y+s p*z < b q+w q*y+s q*z := by
    refine (g.2.1 p hp q hq pq).lt_of_ne ?_
    intro eq
    have also : activePair A a b s w L y z p q := ⟨hp,hq,g,pq,eq⟩
    exact bad ((pivotCriterion lu now.1.1 now.2 also).mpr ok)
  unfold speed
  constructor
  · apply (div_le_div_iff₀ (sub_pos.mpr ij) (sub_pos.mpr lt)).mpr
    linarith only [ei,f.2.1 i hi j hj ij]
  apply (div_lt_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr pq)).mpr
  linarith only [strict,ep]

theorem speedDrops (lu : L ≤ U)
    (old : activePair A a b s w L r x p q) (next : activePair A a b s w L y z i j)
    (lt : r < y) (now : ready A a b s w L U y)
    (ok : satisfies (cuts A a b s w p q) y) (bad : ¬ restored A a b s w L U y) :
    speed s w i j < speed s w p q := by
  have h := speedSecant lu old next lt now ok bad
  exact h.1.trans_lt h.2

/-- Proof-only potential. The implementation does not enumerate future failures. -/
def future (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) : Finset ℝ := by
  classical
  exact (speeds A s w).filter fun v => ∃ y ≥ r, ready A a b s w L U y ∧
    ¬ restored A a b s w L U y ∧
    ∃ z p q, activePair A a b s w L y z p q ∧ v = speed s w p q

theorem futureBound (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) :
    (future A a b s w L U r).card ≤ (speeds A s w).card := by
  classical
  exact card_le_card (filter_subset _ _)

theorem futureDrops (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (step : jump A a b s w L r y) :
    (future A a b s w L U y).card < (future A a b s w L U r).card := by
  classical
  have ⟨x,p,q,h,g⟩ := step
  have bad : ¬ restored A a b s w L U r :=
    fun fit => g.1.not_ge (certifiedBound lu (jumpReady hw start step).2.1 fit)
  have mem : speed s w p q ∈ speeds A s w :=
    mem_image.mpr ⟨(p,q),inOrder.mpr ⟨h.1,h.2.1,h.2.2.2.1⟩,rfl⟩
  have sub : future A a b s w L U y ⊆ future A a b s w L U r := by
    intro v hv
    obtain ⟨m,t,le,rest⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m,t,g.1.le.trans le,rest⟩
  refine card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨speed s w p q,mem_filter.mpr ⟨mem,r,le_rfl,start,bad,x,p,q,h,rfl⟩,?_⟩)
  intro later
  obtain ⟨_,t,le,now,fail,z,i,j,next,eq⟩ := mem_filter.mp later
  have ok := persist (L := L) (U := U) hw
    (fun _ _ c => cutLine h.1 h.2.1 h.2.2.2.1 c) g.2.1 le
  exact (speedDrops lu h next (g.1.trans_le le) now ok fail).ne eq.symm

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
