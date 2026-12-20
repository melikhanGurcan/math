import IntervalCertificates.GroupRatioSharp
import IntervalCertificates.GroupRatioSpare

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M D F r : ℕ} {x m : ℕ → ℕ}

theorem capacityRatio (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) :
    groupMinimum n N (M+1) D F r x m ≤ jumpFactor n * groupMinimum n N M D F r x m := by
  have h := ratioSpare pos hn (barrierWidth t size)
  apply ratioCore t size pos
  · unfold jumpFactor
    split <;> omega
  dsimp only [jumpFactor]
  exact (Nat.add_le_add h (by omega))

theorem manyRatio (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 3 ≤ N-F-D) (hn : N-F-D ≤ n) :
    groupMinimum n N (M+1) D F r x m ≤ (n-1) * groupMinimum n N M D F r x m := by
  have h := ratioUniform pos hn (barrierWidth t size)
  apply ratioCore t size (by omega) (by omega)
  dsimp only
  rw [show n-1-1 = n-2 by omega]
  omega

/-- The two attained minima in the physical model obey the sharp
    factor. The factor itself is attained in ratioAttained. -/
theorem scheduleRatio {d f : Bool → ℕ} {sh : Bool → Fin N → ℝ}
    (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    let K := Desired r (cap d) x m
    ∃ a b, 0 < a ∧
      IsLeast {g | PhysicalAt n N M g d f K sh} a ∧
      IsLeast {g | PhysicalAt n N (M+1) g d f K sh} b ∧
      b ≤ jumpFactor n * a ∧ (3 ≤ N-cap f-cap d → b ≤ (n-1)*a) := by
  intro K
  have a := exactMinimum hN small t size pos hn pay
  have b := exactMinimum hN small t (M := M+1) (fun i hi => Nat.le_succ_of_le (size i hi))
    pos hn (Nat.le_succ_of_le pay)
  refine ⟨_,_,?_,a,b,capacityRatio t size pos hn,fun h => manyRatio t size h hn⟩
  exact lt_of_lt_of_le t.nonempty (Nat.le_add_right r _)

end IntervalCertificates.Acoustic.Capacity
