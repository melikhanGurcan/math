import IntervalCertificates.GroupBound
import IntervalCertificates.GroupSupply

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M r g : ℕ} {d f : Bool → ℕ} {x m : ℕ → ℕ} {sh : Bool → Fin N → ℝ}

def groupMinimum (n N M D F r : ℕ) (x m : ℕ → ℕ) :=
  let t := N-F-D
  let k := N-F-barrier N M F D r x m-1
  optimum r M D (active n t k) (spare n t k) m

theorem barrierWidth {F D : ℕ} (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D + m i ≤ M) :
    2 * (N-F-barrier N M F D r x m-1) ≤ N-F-D := by
  have := t.nonempty
  have h : r-1 < r := by omega
  have := t.lo (r-1) h
  have := t.ordered (r-1) h
  have := size (r-1) h
  unfold barrier
  split <;> omega

/-- Exact capacity at any prescribed group count, including zero. -/
theorem scheduleExact (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    PhysicalAt n N M g d f (Desired r (cap d) x m) sh ↔
    groupMinimum n N M (cap d) (cap f) r x m ≤ g := by
  have k := barrierWidth t size
  by_cases hg : 0 < g
  · exact scheduleCriterion hN hg small t size pos hn rfl pay
      (bound pos hn k) (supply pos hn k)
  constructor
  · rintro ⟨_,s,_⟩
    exact False.elim (hg s.hg)
  intro e
  exact False.elim (hg (lt_of_lt_of_le t.nonempty (le_trans (Nat.le_add_right r _) e)))

/-- The formula is attained and no smaller group count can work. -/
theorem exactMinimum (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    IsLeast {u | PhysicalAt n N M u d f (Desired r (cap d) x m) sh}
      (groupMinimum n N M (cap d) (cap f) r x m) :=
  ⟨(scheduleExact hN small t size pos hn pay).mpr le_rfl,
   fun _ h => (scheduleExact hN small t size pos hn pay).mp h⟩

end IntervalCertificates.Acoustic.Capacity
