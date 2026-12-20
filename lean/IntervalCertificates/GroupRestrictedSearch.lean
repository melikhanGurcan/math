import IntervalCertificates.GroupFixedEnvelope

/- One capacity cutoff works for all initial costs and step sizes. -/
namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated

variable {n t a h j k y : ℕ}

def baseRoom (t : ℕ) := max (t-1) (pairs (t-1))

theorem activeRise (hn : t ≤ n) (hk : k+1 ≤ t/2) :
    active n t k + 1 ≤ active n t (k+1) := by
  unfold active
  rw [if_neg (show k+1 ≠ 0 by omega),if_neg (show ¬t ≤ 2*k+1 by omega)]
  by_cases z : k=0
  · rw [if_pos z]
    omega
  rw [if_neg z]
  have p : pairs (2*k-1)+1 ≤ pairs (2*(k+1)-1) := by
    have s := Construction.nextPairs (2*k-1)
    have m := pairsMono (show 2*k-1+1 ≤ 2*(k+1)-1 by omega)
    omega
  have u : k*(n-k)+pairs k+1 ≤ (k+1)*(n-(k+1))+pairs (k+1) := by
    have w : n-k = (n-(k+1))+1 := by omega
    rw [w,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Construction.nextPairs]
    omega
  omega

theorem activeGrow (hn : t ≤ n) (kj : k ≤ j) (jt : j ≤ t/2) :
    active n t k+(j-k) ≤ active n t j := by
  induction j, kj using Nat.le_induction with
  | base => simp
  | succ j kj ih =>
    have := activeRise hn jt
    have := ih (by omega)
    omega

def cutoffSet (n t : ℕ) :=
  (range (t/2+1)).filter (fun j => active n t j ≤ baseRoom t)

theorem cutoffExists (n t : ℕ) : (cutoffSet n t).Nonempty := by
  exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [active]⟩⟩

def roomCutoff (n t : ℕ) := (cutoffSet n t).max' (cutoffExists n t)

theorem cutoffExact (hn : t ≤ n) (hj : j ≤ t/2) :
    active n t j ≤ baseRoom t ↔ j ≤ roomCutoff n t := by
  constructor
  · intro h
    exact le_max' _ j (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  intro h
  have a : roomCutoff n t ∈ cutoffSet n t := max'_mem _ _
  obtain ⟨step,low⟩ := mem_filter.mp a
  have lim := mem_range.mp step
  have := activeGrow hn h (by omega)
  omega

theorem cutoffExcess (hn : t ≤ n) (hj : j ≤ t/2) :
    baseRoom t+(j-roomCutoff n t) ≤ spare n t j := by
  have low : baseRoom t ≤ spare n t j := le_max_left ..
  have high : active n t j ≤ spare n t j := le_max_right ..
  by_cases h : j ≤ roomCutoff n t
  · omega
  have inc := activeGrow hn (by omega : roomCutoff n t+1 ≤ j) hj
  have e : ¬active n t (roomCutoff n t+1) ≤ baseRoom t := by
    rw [cutoffExact hn (by omega)]
    omega
  omega

def firstEnd (n t h : ℕ) := max ((t+1)/2) (t-h-1-roomCutoff n t)

theorem firstFeasible (ht : 2 ≤ t) (hn : t ≤ n) :
    firstEnd n t h ∈ Ico ((t+1)/2) t ∧
    spare n t (t-firstEnd n t h-h-1) = baseRoom t := by
  unfold firstEnd
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  exact max_eq_left ((cutoffExact hn (by omega)).mpr (by omega))

theorem firstWins (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    stepEnvelope n t a h = stepCost n t a h (firstEnd n t h) := by
  obtain ⟨e,u⟩ := firstFeasible (h:=h) ht hn
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup e)
  intro y hy
  let Y := firstEnd n t h
  let A := stepCost n t a h Y
  let P := baseRoom t
  let V := spare n t (t-y-h-1)
  have up : Y < t := (mem_Ico.mp e).2
  have low : (t+1)/2 ≤ y := (mem_Ico.mp hy).1
  have p : t-1 ≤ P := le_max_left ..
  have r : P ≤ V := le_max_left ..
  have w : 1 ≤ A ∧ a*fullRoom n t+h ≤ Y+(A-1)*P := by
    apply (ceiling (by omega : 0 < P)).mp
    unfold A stepCost
    dsimp only
    rw [show spare n t (t-Y-h-1) = P from u]
  have hq : n-1 ≤ a*fullRoom n t :=
    (fullRoomBase ht hn).1.trans (Nat.le_mul_of_pos_left _ ha)
  have two : 2 ≤ A := by
    by_contra! b
    have g := w.2
    rw [show A-1=0 by omega,zero_mul] at g
    omega
  have z : P+(Y-y) ≤ V := by
    have s := cutoffExcess hn (by omega : t-y-h-1 ≤ t/2)
    exact le_trans (Nat.add_le_add_left (by unfold Y firstEnd;omega) _) s
  have paid := Nat.mul_le_mul_left (A-1) z
  rw [Nat.mul_add] at paid
  have l : Y-y ≤ (A-1)*(Y-y) := Nat.le_mul_of_pos_left _ (by omega)
  exact (ceiling (by omega : 0 < V)).mpr (show 1 ≤ A ∧ a*fullRoom n t+h ≤ y+(A-1)*V by omega)

theorem stepFormula (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    stepEnvelope n t a h =
      1+((a*fullRoom n t+h-firstEnd n t h)+baseRoom t-1)/baseRoom t := by
  rw [firstWins ht hn ha hh]
  unfold stepCost
  dsimp only
  rw [(firstFeasible ht hn).2]

end IntervalCertificates.Acoustic.Capacity

