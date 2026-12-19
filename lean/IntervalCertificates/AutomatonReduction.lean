import IntervalCertificates.AutomatonMasks
import IntervalCertificates.LanguageCounts

/- The remaining reduction has a precise interface. The following transfer
   theorem is conditional. The finite comparison and minimization are
   checked separately by the program accompanying the article. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open scoped Classical
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev Search := Comparison × (Comparison → Prop)

def initialSearch : Search := (prune start,fun _ => False)
def extendSearch (x : Search) (k : Fin 7) : Search :=
  (nextPair x.1 k k,nextCandidates x.1 x.2 k)
def winner (x : Search) : ℕ := if (∀ C, x.2 C → ¬ equal C) then 1 else 0

def after {m : ℕ} (w : Word m) : Search := (compareWords w w,candidates w)

theorem searchEmpty (w : Word 0) : after w = initialSearch := by
  rw [after,compareZero,candidatesZero]
  rfl

theorem searchStep {m : ℕ} (w : Word (m+1)) :
    after w = extendSearch (after (init w)) (w (Fin.last m)) := by
  rw [after,compareStep,candidatesStep]
  rfl

/-- A relation witnessing agreement of the initial states, acceptance
    indicators and all seven transitions. It need only cover reachable
    states, and may relate more than one search state to each index. -/
def Refines (R : Search → Fin 10 → Prop) : Prop :=
  R initialSearch 0 ∧
    ∀ x i, R x i → winner x = Language.accepting i ∧
      ∀ k, R (extendSearch x k) (Language.transition i k)

variable {R : Search → Fin 10 → Prop}

private def runState : (m : ℕ) → Word m → Fin 10 :=
  Nat.rec (motive := fun m => Word m → Fin 10) (fun _ => 0)
    (fun n f w => Language.transition (f (init w)) (w (Fin.last n)))

private theorem runStep {m : ℕ} (w : Word (m+1)) :
    runState (m+1) w = Language.transition (runState m (init w)) (w (Fin.last m)) := rfl

private theorem follows (h : Refines R) {m : ℕ} (w : Word m) :
    R (after w) (runState m w) := by
  induction m with
  | zero => rw [searchEmpty]; exact h.1
  | succ m ih =>
    rw [searchStep,runStep]
    exact (h.2 _ _ (ih _)).2 _

private def wordAppend (m : ℕ) : Word m × Fin 7 ≃ Word (m+1) where
  toFun x := snoc x.1 x.2
  invFun w := (init w,w (Fin.last m))
  left_inv x := by simp
  right_inv w := snocInit w

private theorem sumContinuations (m n : ℕ) :
    (∑ w : Word m, Language.continuations n (runState m w)) =
      Language.continuations (m+n) 0 := by
  induction m generalizing n with
  | zero =>
    rw [Fintype.sum_unique,Nat.zero_add]
    rfl
  | succ m ih =>
    let f := fun w : Word (m+1) => Language.continuations n (runState (m+1) w)
    change (∑ w, f w) = _
    rw [← Fintype.sum_equiv (wordAppend m) (fun x => f (wordAppend m x)) f
      (fun _ => rfl),Fintype.sum_prod_type]
    rw [show m+1+n = m+(n+1) by omega,← ih]
    apply sum_congr rfl
    intro w _
    rw [Language.next]
    unfold Language.step
    apply sum_congr rfl
    intro k _
    change Language.continuations n (runState (m+1) (snoc w k)) = _
    rw [runStep,initSnoc,snocLast]

/-- Conditional bridge from the exact number of real support families
    to the concrete reduced recurrence. -/
theorem countOfRefinement (h : Refines R) (m : ℕ) :
    Fintype.card ↥(Set.range (supportsOf (m := m))) = Language.continuations m 0 := by
  rw [familyCount,selectedCount,Fintype.card_subtype,Finset.card_filter]
  refine Eq.trans ?_ (sumContinuations m 0)
  apply sum_congr rfl
  intro w _
  refine Eq.trans ?_ (h.2 _ _ (follows h w)).1
  unfold winner
  by_cases hw : selected w
  · exact (if_pos hw).trans (if_pos hw).symm
  · exact (if_neg hw).trans (if_neg hw).symm

theorem recurrenceOfRefinement (h : Refines R) (n : ℕ) :
    selectedCount (n+8) + 14 * selectedCount (n+5) =
      6 * selectedCount (n+7) + selectedCount (n+6) + 8 * selectedCount (n+3) := by
  have g (m : ℕ) := (familyCount m).symm.trans (countOfRefinement h m)
  simp only [g]
  exact Language.recurrence n 0

end
end IntervalCertificates.Pentagons.Automaton
