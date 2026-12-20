import IntervalCertificates.GroupReservoir

namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
variable {n t k e : ℕ}

theorem optimumFamily (kp : 0 < k) (hn : t ≤ n) (hk : 2*k ≤ t) :
    ∃ A, Reservoir n t k (active n t k) A := by
  have one := universal kp hn hk
  have two := centres kp hn hk
  have main : ∃ A, Reservoir n t k (max (n-1 + pairs (2*k-1)) (k*(n-k) + pairs k)) A := by
    rcases le_total (n-1 + pairs (2*k-1)) (k*(n-k) + pairs k) with h|h
    · rw [max_eq_right h]; exact two
    rw [max_eq_left h]; exact one
  rw [active,if_neg kp.ne']
  by_cases ht : t ≤ 2*k+1
  · rw [if_pos ht]
    rcases le_total (max (n-1 + pairs (2*k-1)) (k*(n-k) + pairs k))
      (pairs (min n (2*k+1))) with h|h
    · rw [max_eq_right h]; exact dense kp hn ht
    rw [max_eq_left h]; exact main
  rw [if_neg ht,max_eq_left (Nat.zero_le _)]
  exact main

theorem pairsEnough (ht : 4 ≤ t) : t-1 ≤ pairs (t-1) := by
  have x : 0 < pairs (t-2) := by
    unfold pairs
    rw [← Nat.choose_two_right]
    exact Nat.choose_pos (by omega)
  have z := nextPairs (t-2)
  rw [show t-2+1 = t-1 by omega] at z
  omega

theorem spareFamily (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) (he : e ≤ spare n t k) :
    ∃ b, Graph n b ∧ b.m = e ∧
      (b.v < t ∨ b.ν ≤ k ∨ (t ≤ 3 ∧ b.m+1 = t ∧ b.v = t ∧ b.ν = 1)) := by
  by_cases h : e ≤ pairs (t-1)
  · obtain ⟨b,g,m,v⟩ := shortFamily (n:=n) (by omega) h
    exact ⟨_,g,m,.inl (by omega)⟩
  by_cases u : e ≤ t-1
  · have ts : t ≤ 3 := by
      by_contra bad
      exact h (u.trans (pairsEnough (by omega)))
    have p : e = t-1 := by
      have : t = 2 ∨ t = 3 := by omega
      rcases this with rfl|rfl <;> norm_num [pairs] at h <;> omega
    have g := forest (t:=t) (k:=e) hn (by omega) (by omega)
    exact ⟨_,g,rfl,.inr (.inr ⟨ts,by dsimp;omega,rfl,by dsimp;omega⟩)⟩
  unfold spare at he
  have a : e ≤ active n t k := by omega
  have kp : 0 < k := by
    by_contra bad
    rw [active,if_pos (by omega)] at a
    omega
  obtain ⟨A,m⟩ := optimumFamily kp hn hk
  obtain ⟨b,g,eq,p⟩ := trim m a
  exact ⟨_,g,eq,.inr (.inl p)⟩

end IntervalCertificates.Acoustic.Capacity.Construction

namespace IntervalCertificates.Acoustic.Capacity
open Construction

/-- All edge counts through the active and spare capacities are realized
by actual simple graphs. This includes k = 0 and the two small thresholds. -/
theorem supply {n t k : ℕ} (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    Supply n t k (spare n t k) (active n t k) := by
  refine ⟨?_,?_,fun _ => spareFamily pos hn hk⟩
  · intro kp
    rw [active,if_neg kp.ne']
    omega
  intro kp e lo hi
  obtain ⟨A,h⟩ := optimumFamily kp hn hk
  exact grow kp hk h lo hi

end IntervalCertificates.Acoustic.Capacity
