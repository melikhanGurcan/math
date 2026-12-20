import IntervalCertificates.GroupRatio

/- Exact arithmetic at threshold two. At the last allowed count the
   effective capacity is the star or the triangle. Beyond that count
   every additional site needs a group of its own. -/
namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M D F r g : ℕ} {x m : ℕ → ℕ}

theorem twoEndpoints (t : Target (N-F-D) r x m) (two : N-F-D = 2) :
    r = 1 ∧ x 0 = 1 ∧ m 0 = 1 ∧ (∀ q, Desired r D x m q ↔ q = N-F-1) := by
  have z := t.nonempty
  have single (i : ℕ) (hi : i < r) : x i = 1 ∧ m i = 1 := by
    have := t.lo i hi
    have := t.ordered i hi
    have := t.hi i hi
    omega
  obtain ⟨a,b⟩ := single 0 z
  refine ⟨?_,a,b,?_⟩
  · by_contra h
    have u := t.gaps 0 1 (by decide) (by omega)
    have v := single 1 (by omega)
    omega
  intro q
  constructor
  · rintro ⟨i,hi,v,w⟩
    have := single i hi
    omega
  exact fun e => ⟨0,z,by omega,by omega⟩

theorem twoCapacity (hn : 2 ≤ n) :
    active n 2 1 = jumpFactor n - 1 ∧ spare n 2 1 = jumpFactor n - 1 := by
  have ub := ratioSpare (t:=2) (k:=1) (by decide) hn (by decide)
  rw [show max (2-1) (pairs (2-1)) = 1 by rfl,mul_one] at ub
  change spare n 2 1 ≤ jumpFactor n - 1 at ub
  have low : jumpFactor n - 1 ≤ active n 2 1 := by
    by_cases e : n = 3
    · subst n
      decide
    unfold jumpFactor active
    rw [if_neg e, if_neg (by decide : 1 ≠ 0)]
    omega
  have h : active n 2 1 ≤ spare n 2 1 := le_max_right ..
  exact ⟨le_antisymm (h.trans ub) low,le_antisymm ub (low.trans h)⟩

theorem twoClipped (t : Target (N-F-D) r x m) (two : N-F-D = 2)
    (hn : 2 ≤ n) (top : M = N-F-1) :
    groupMinimum n N M D F r x m ≤ g ↔ M ≤ g * (jumpFactor n - 1) := by
  obtain ⟨rfl, x0, m0, _⟩ := twoEndpoints t two
  have on : N-F-barrier N M F D 1 x m-1 = 1 := by
    unfold barrier
    rw [show 1-1 = 0 by rfl, if_pos (show M = D+m 0 by omega)]
    omega
  have positive : 0 < jumpFactor n-1 := by unfold jumpFactor; split <;> omega
  obtain ⟨q,u⟩ := twoCapacity hn
  unfold groupMinimum
  dsimp only
  rw [two,on,q,u]
  unfold optimum
  rw [sum_range_one,ceiling positive]
  unfold room
  rw [if_pos (show M = D+m 0 by omega)]
  by_cases hg : 1 ≤ g
  · rw [add_comm, ← Nat.succ_mul, show (g-1).succ = g by omega, and_iff_right hg]
  have h : g = 0 := by omega
  subst g
  rw [zero_mul]
  omega

theorem twoUnclipped (t : Target (N-F-D) r x m) (two : N-F-D = 2)
    (large : N-F ≤ M) :
    groupMinimum n N M D F r x m = M := by
  obtain ⟨rfl, _, m0, _⟩ := twoEndpoints t two
  have off : N-F-barrier N M F D 1 x m-1 = 0 := by
    unfold barrier
    rw [show 1-1 = 0 by rfl,if_neg (show M ≠ D+m 0 by omega)]
    omega
  unfold groupMinimum
  dsimp only
  rw [two,off,show spare n 2 0 = 1 by rfl]
  unfold optimum
  rw [sum_range_one,Nat.div_one]
  unfold room
  rw [if_neg (show M ≠ D+m 0 by omega)]
  omega

end IntervalCertificates.Acoustic.Capacity
