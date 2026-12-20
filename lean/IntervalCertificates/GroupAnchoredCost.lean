import IntervalCertificates.GroupAnchoredPlan

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget

variable {n N M D F r g R h u : ℕ} {x m : ℕ → ℕ}

/-- The charge for splitting the spare slots across two stages. -/
def premium (a b u : ℕ) :=
  if 0 < a%u ∧ 0 < b%u ∧ a%u+b%u ≤ u then 1 else 0

theorem roundedForm (a : ℕ) (p : 0 < u) :
    rounded a u = a/u + (if a%u = 0 then 0 else 1) := by
  have h := Nat.div_add_mod a u
  rw [Nat.mul_comm] at h
  have b := Nat.mod_lt a p
  apply Nat.div_eq_of_lt_le <;> split <;> simp only [Nat.add_mul, Nat.zero_mul, Nat.one_mul] <;> omega

theorem splitCost (a b : ℕ) (p : 0 < u) :
    rounded a u + rounded b u = rounded (a+b) u + premium a b u := by
  have e : rounded (a+b) u = a/u + b/u +
      (if a%u+b%u = 0 then 0 else if a%u+b%u ≤ u then 1 else 2) := by
    have h := Nat.div_add_mod a u
    have w := Nat.div_add_mod b u
    rw [Nat.mul_comm] at h w
    have := Nat.mod_lt a p
    have := Nat.mod_lt b p
    apply Nat.div_eq_of_lt_le <;> split_ifs <;>
      simp only [Nat.add_mul, Nat.zero_mul, Nat.one_mul, Nat.two_mul] <;> omega
  rw [e,roundedForm a p,roundedForm b p]
  unfold premium
  have := Nat.mod_lt a p
  have := Nat.mod_lt b p
  split_ifs <;> omega

theorem freeCost (t : Target (N-F-D) r x m) (sz : ∀ i < r, D+m i ≤ M)
    (hp : 0 < h) :
    groupMinimum n N (M+h) D F r x m =
    r+rounded (M+h-∑ i ∈ range r, m i) (spare n (N-F-D) (N-F-(M+h)-1)) := by
  have z := sz (r-1) (Nat.sub_lt t.nonempty (by decide))
  have e : N-F-barrier N (M+h) F D r x m-1 = N-F-(M+h)-1 := by
    rw [barrier,if_neg (by omega)]
    omega
  have a (Q : ℕ) : (∑ i ∈ range r, room (M+h) D Q (m i)) = ∑ i ∈ range r, m i := by
    apply sum_congr rfl
    intro i hi
    have := sz i (mem_range.mp hi)
    rw [room,if_neg (by omega)]
  simp only [groupMinimum,optimum,e,a,rounded]

/-- Relative to a freely redesigned final catalogue, the minimum number
    of slots needed for two stages differs by exactly zero or one. -/
theorem costIdentity (t : Target (N-F-D) r x m) (sz : ∀ i < r, D+m i ≤ M)
    (hp : 0 < h) (p : 2 ≤ N-F-D) (mass : (∑ i ∈ range r, m i) ≤ M) :
    let U := spare n (N-F-D) (N-F-(M+h)-1)
    let e := M - ∑ i ∈ range r, m i
    r+rounded e U + rounded h U =
      groupMinimum n N (M+h) D F r x m + premium e h U := by
  intro U e
  have u : 0 < U := by unfold U spare; omega
  have eq : M+h-(∑ i ∈ range r, m i) = e+h := by unfold e; omega
  rw [freeCost t sz hp,eq,add_assoc,splitCost _ _ u,← add_assoc]

end IntervalCertificates.Acoustic.Capacity.Anchored
