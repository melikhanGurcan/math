import IntervalCertificates.GroupCharge

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated

variable {n t k : ℕ} {a : Isolated.Group}

theorem pairsMono {i j : ℕ} (h : i ≤ j) : pairs i ≤ pairs j :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h _))

/-- Every simple graph fits on its incident labels. -/
theorem simpleCost (h : Graph n a) : a.m ≤ pairs a.v := by
  obtain ⟨E,c,v,o⟩ := network h
  rw [← c,← v]
  exact o.full

/-- Extremal bound with at least t incident labels. The dense
    regime allows the additional clique term exactly when its
    support can accommodate those labels. -/
theorem edgeMaximum (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t)
    (gr : Graph n a) (inc : t ≤ a.v) (small : a.ν ≤ k) :
    a.m ≤ active n t k := by
  obtain ⟨v,_,low⟩ := graphValid gr
  have jpos := low (pos.trans inc)
  unfold active
  rw [if_neg (by omega : k ≠ 0)]
  by_cases h : a.v ≤ 2*a.ν+1
  · apply le_max_of_le_right
    rw [if_pos (by omega : t ≤ 2*k+1)]
    exact (simpleCost gr).trans (pairsMono (by omega))
  apply le_max_of_le_left
  obtain ⟨E,c,z,o⟩ := network gr
  rw [← c]
  exact (o.sparse (z.trans_le v) (by omega)).trans (upEdge jpos small (hk.trans hn))

/-- All upper-bound hypotheses for the group-count criterion hold
    without importing a matching min-max theorem. -/
theorem bound (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    Bound n t k (spare n t k) (active n t k) := by
  constructor
  · intro b g h
    exact (simpleCost g).trans ((pairsMono (show b.v ≤ t-1 by omega)).trans
      ((le_max_right ..).trans (le_max_left ..)))
  · intro b g h l
    exact edgeMaximum pos hn hk g h l
  · intro p
    unfold active
    rw [if_neg (by omega : k ≠ 0)]
    omega
  · exact le_max_right ..
  unfold spare
  omega

end IntervalCertificates.Acoustic.Capacity
