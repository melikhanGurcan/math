import IntervalCertificates.ClockCentreEnvelope

/- Correctness of a simultaneous pruning pass. Ties at the trial
   value are allowed, including a whole interval of zeros. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre

open Finset

variable {I : Type} {A B C D : Finset I} {h v : I → ℝ} {u r : ℝ}

def dominates (A C : Finset I) (h v : I → ℝ) (r : ℝ) : Prop :=
  ∀ i ∈ A, ∃ j ∈ C, h i-v i*r ≤ h j-v j*r

theorem parallelKeep {a b t r : ℝ} (le : a ≤ b) : a-t*r ≤ b-t*r := by
  linarith only [le]

theorem keepRight {a b p q t r : ℝ} (pq : p < q)
    (cut : (b-a)/(q-p) ≤ t) (le : t ≤ r) : b-q*r ≤ a-p*r := by
  have m := (div_le_iff₀ (sub_pos.mpr pq)).mp (cut.trans le)
  linarith only [m]

theorem keepLeft {a b p q t r : ℝ} (pq : p < q)
    (cut : t ≤ (b-a)/(q-p)) (le : r ≤ t) : a-p*r ≤ b-q*r := by
  have m := (le_div_iff₀ (sub_pos.mpr pq)).mp (le.trans cut)
  linarith only [m]

theorem belowSubset (sub : C ⊆ A) (sub' : D ⊆ B) (ok : below A B h v r) :
    below C D h v r := fun i hi j hj => ok i (sub hi) j (sub' hj)

theorem belowLift (left : dominates A C h v r) (right : dominates B D h v r)
    (ok : below C D h v r) : below A B h v r := by
  intro i hi j hj
  obtain ⟨k,hk,lk⟩ := left i hi
  obtain ⟨l,hl,rl⟩ := right j hj
  exact (add_le_add lk rl).trans (ok k hk l hl)

/-- If the trial fails, preserve both envelopes on the right, including
    the trial. On the other side even the reduced family must fail. -/
theorem pruneRight (hw : ∀ i, 0 ≤ v i) (sub : C ⊆ A) (sub' : D ⊆ B)
    (failed : ¬ below A B h v u)
    (keep : ∀ t ≥ u, dominates A C h v t ∧ dominates B D h v t) :
    ∀ r, below A B h v r ↔ below C D h v r := by
  intro r
  refine ⟨belowSubset sub sub',fun ok => ?_⟩
  rcases le_total u r with le|le
  · exact belowLift (keep r le).1 (keep r le).2 ok
  exact (failed (belowLift (keep u le_rfl).1 (keep u le_rfl).2 (belowMono hw ok le))).elim

/-- A nonpositive trial retains both left envelopes. No strict sign
    test or unique root assumption is required. -/
theorem pruneLeft (hw : ∀ i, 0 ≤ v i) (sub : C ⊆ A) (sub' : D ⊆ B)
    (pass : below A B h v u)
    (keep : ∀ t ≤ u, dominates A C h v t ∧ dominates B D h v t) :
    ∀ r, below A B h v r ↔ below C D h v r := by
  intro r
  refine ⟨belowSubset sub sub',fun ok => ?_⟩
  rcases le_total r u with le|le
  · exact belowLift (keep r le).1 (keep r le).2 ok
  exact belowMono hw pass le

theorem singletonTest [DecidableEq I] (h v : I → ℝ) (i j : I) (r : ℝ) :
    below {i} {j} h v r ↔ h i + h j ≤ (v i + v j)*r := by
  simp only [below,mem_singleton,forall_eq]
  constructor <;> intro e <;> linarith only [e]

/-- At most one unpaired line on each side. A parallel pair always
    contributes a deletion, as do at least half the crossing pairs. -/
theorem discardedBound {before after parallel crossing deleted : ℕ}
    (pairs : before ≤ 2*(parallel+crossing)+2) (half : crossing ≤ 2*deleted)
    (account : after+parallel+deleted = before) (long : 2 < before) :
    after < before ∧ before-2 ≤ 4*(before-after) := by
  omega

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre
