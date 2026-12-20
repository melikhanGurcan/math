import IntervalCertificates.HiddenRefutation

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type} {t : I → ℝ} {s : Finset I} {ε : ℝ} {h k : ℕ}

theorem rectangle {a b x y : ℕ} (ab : a ≤ b) (xy : x ≤ y) :
    a*y + b*x ≤ a*x + b*y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  have := Nat.mul_le_mul_left d xy
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- Comparing two consecutive prices locates the first maximizing
    integer price. Subtraction does not appear in the comparison. -/
theorem threshold (pos : 0 ≤ ε) :
    priced t ε s k + h < priced t ε s (k+1) ↔ k < saving t ε s h := by
  have eq := saveEq t ε s h
  constructor
  · intro up
    by_contra no
    have le := le_of_not_gt no
    obtain ⟨j,r⟩ := paid t ε s k
    have a := pricedLe t ε s (k+1) j
    rw [Nat.mul_succ] at a
    have hj : h < j := by omega
    have bound := supportLine pos t s h j
    have rect := rectangle (le_of_lt hj) le
    have b := pricedLe t ε s (k+1) h
    rw [Nat.mul_succ] at b
    omega
  intro lt
  by_contra no
  obtain ⟨j,r⟩ := paid t ε s (k+1)
  rw [Nat.mul_succ] at r
  have a := pricedLe t ε s k j
  have jh : j ≤ h := by omega
  have bound := supportLine pos t s h j
  have rect := rectangle jh (show k+1 ≤ saving t ε s h from lt)
  rw [Nat.mul_succ,Nat.mul_succ] at rect
  have b := pricedLe t ε s k (h+1)
  rw [Nat.succ_mul] at b
  omega

/-- Midpoint search with a natural bound on the number of steps. -/
def narrow (f : ℕ → ℕ) (h fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo _ => lo)
    (fun _ next lo hi =>
      if lo < hi then
        let m := (lo+hi)/2
        if f m + h < f (m+1) then next (m+1) hi else next lo m
      else lo) fuel

def locate (f : ℕ → ℕ) (h lo hi : ℕ) := narrow f h (hi-lo) lo hi

theorem narrowExact (pos : 0 ≤ ε) (fuel lo hi : ℕ) (room : hi - lo ≤ fuel)
    (a : lo ≤ saving t ε s h) (b : saving t ε s h ≤ hi) :
    narrow (priced t ε s) h fuel lo hi = saving t ε s h := by
  induction fuel generalizing lo hi with
  | zero =>
    change lo = _
    omega
  | succ r ih =>
    let m := (lo+hi)/2
    change (if lo < hi then
      if priced t ε s m + h < priced t ε s (m+1)
      then narrow (priced t ε s) h r (m+1) hi else narrow (priced t ε s) h r lo m
      else lo) = _
    split
    · split
      · next test =>
          have w := (threshold pos).mp test
          exact ih _ _ (by unfold m; omega) (by omega) b
      · next test =>
          have w := (threshold pos).not.mp test
          exact ih _ _ (by unfold m; omega) a (by omega)
    · omega

theorem locateExact (pos : 0 ≤ ε) (lo hi : ℕ)
    (a : lo ≤ saving t ε s h) (b : saving t ε s h ≤ hi) :
    locate (priced t ε s) h lo hi = saving t ε s h :=
  narrowExact pos _ _ _ le_rfl a b

theorem search (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h : ℕ) :
    locate (priced t ε s) h 0 s.card = saving t ε s h := by
  have := bound (allDrops t ε s h)
  apply locateExact pos _ _ (Nat.zero_le _)
  unfold saving
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual
