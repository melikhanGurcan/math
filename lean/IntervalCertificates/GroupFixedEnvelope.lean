import IntervalCertificates.GroupRestricted

/- Sharp joint envelope in the threshold, initial cost and number of
   added sites. The same endpoint covers clipped and unclipped targets. -/
namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n t a h y N M F D r A H S T U V : ℕ} {x m : ℕ → ℕ}

def stepCost (n t a h y : ℕ) :=
  let V := spare n t (t-y-h-1)
  1 + ((a * fullRoom n t + h - y) + V - 1) / V

def stepEnvelope (n t a h : ℕ) :=
  (Ico ((t+1)/2) t).sup (stepCost n t a h)

/-- Replace the first r-1 run charges by at most H each. The last
    run can lose at most H-y capacity. -/
theorem stepArithmetic (hr : 1 ≤ r) (ra : r ≤ a)
    (v : 0 < V) (vh : V ≤ H) (yh : y ≤ H) (uh : U ≤ H)
    (paid : M ≤ S+(a-r)*U) (diff : S+y ≤ T+H)
    (low : 1 ≤ A) (rate : a*H+h ≤ y+(A-1)*V) :
    r ≤ A ∧ M+h ≤ T+(A-r)*V := by
  have sum : H+(r-1)*H+(a-r)*H = a*H := by
    rw [add_comm H,← Nat.succ_mul,show (r-1).succ=r by omega,
      ← Nat.add_mul,Nat.add_sub_of_le ra]
  have first := Nat.mul_le_mul_left (r-1) vh
  have last := Nat.mul_le_mul_left (a-r) uh
  have le : r ≤ A := by
    by_contra z
    have bad := Nat.mul_lt_mul_of_pos_right (by omega : A-1 < r-1) v
    omega
  have rem : (r-1)*V+(A-r)*V = (A-1)*V := by
    rw [← Nat.add_mul,show r-1+(A-r) = A-1 by omega]
  exact ⟨le,by omega⟩

theorem stepRooms (tar : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M)
    (hn : N-F-D ≤ n) (ht : 2 ≤ N-F-D) (hh : 1 ≤ h)
    {Q Q' : ℕ} (qh : Q ≤ fullRoom n (N-F-D)) :
    (∑ i ∈ range r, room M D Q (m i)) + min (N-F-D-1) (M-D) ≤
    (∑ i ∈ range r, room (M+h) D Q' (m i)) + fullRoom n (N-F-D) := by
  have hr := tar.nonempty
  have lr : r-1 < r := by omega
  have z := tar.hi (r-1) lr
  have e := size (r-1) lr
  have high := (fullRoomBase ht hn).1
  have early : (∑ i ∈ range (r-1), room M D Q (m i)) =
      ∑ i ∈ range (r-1), room (M+h) D Q' (m i) := by
    refine sum_congr rfl fun i hi => ?_
    have g := tar.gaps i (r-1) (mem_range.mp hi) lr
    have o := tar.ordered (r-1) lr
    unfold room
    rw [if_neg (show M ≠ D+m i by omega),if_neg (show M+h ≠ D+m i by omega)]
  have left : (∑ i ∈ range r, room M D Q (m i)) =
      (∑ i ∈ range (r-1), room M D Q (m i)) + room M D Q (m (r-1)) := by
    rw [← sum_range_succ, Nat.sub_add_cancel hr]
  have right : (∑ i ∈ range r, room (M+h) D Q' (m i)) =
      (∑ i ∈ range (r-1), room (M+h) D Q' (m i)) + room (M+h) D Q' (m (r-1)) := by
    rw [← sum_range_succ, Nat.sub_add_cancel hr]
  rw [left, right, early]
  unfold room
  split <;> split <;> omega

/-- Exact sharp upper bound for a positive step, conditional on the
    original cost. Attainment is established in stepAttained. -/
theorem stepUpper (tar : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (ht : 2 ≤ N-F-D) (hn : N-F-D ≤ n) (hh : 1 ≤ h) :
    groupMinimum n N (M+h) D F r x m ≤
      stepEnvelope n (N-F-D) (groupMinimum n N M D F r x m) h := by
  let t := N-F-D
  let y := min (t-1) (M-D)
  let k := N-F-barrier N M F D r x m-1
  let j := N-F-barrier N (M+h) F D r x m-1
  let H := fullRoom n t
  let U := spare n t k
  let V := spare n t j
  let a := groupMinimum n N M D F r x m
  let A := stepEnvelope n t a h
  have hr := tar.nonempty
  have endsz := size (r-1) (by omega)
  have order := tar.ordered (r-1) (by omega)
  have lo : t ≤ 2*x (r-1) := tar.lo (r-1) (by omega)
  have ht' : 2 ≤ t := ht
  have hy : (t+1)/2 ≤ y ∧ y < t := by unfold y; omega
  have eq : j = t-y-h-1 := by
    unfold j barrier
    rw [if_neg (show M+h ≠ D+m (r-1) by omega)]
    unfold y t
    omega
  have up : t-1 ≤ U := le_trans (le_max_left ..) (le_max_left ..)
  have vp : t-1 ≤ V := le_trans (le_max_left ..) (le_max_left ..)
  have cap : U ≤ H := fullRoomBound ht hn (barrierWidth tar size)
  have large : V ≤ H := fullRoomBound ht hn (by omega)
  have qa : active n t k ≤ H := le_trans (le_max_right ..) cap
  have fits : stepCost n t a h y ≤ A := le_sup (mem_Ico.mpr hy)
  have rate : 1 ≤ A ∧ a*H+h ≤ y+(A-1)*V := by
    apply (ceiling (by omega : 0 < V)).mp
    unfold V
    rw [eq]
    exact fits
  have old := (ceiling (by omega : 0 < U)).mp
    (show optimum r M D (active n t k) U m ≤ a from le_rfl)
  have diff := stepRooms (Q':=active n t j) tar size hn ht hh qa
  apply (ceiling (by omega : 0 < V)).mpr
  exact stepArithmetic hr old.1 (by omega : 0 < V) large (by omega : y ≤ H) cap
    old.2 diff rate.1 rate.2

end IntervalCertificates.Acoustic.Capacity
