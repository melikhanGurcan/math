import IntervalCertificates.GroupSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IntervalCertificates.Acoustic.Capacity

private theorem twicePairs (z : ℕ) :
    2 * (pairs z : ℤ) = (z : ℤ) * (z - 1 : ℤ) := by
  have h : 2 ∣ z * (z-1) := by
    rcases (show z % 2 = 0 ∨ (z-1) % 2 = 0 by omega) with e|e
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _
  have e : 2 * pairs z = z*(z-1) := Nat.mul_div_cancel' h
  cases z with
  | zero => change 2 * ((0 : ℕ) : ℤ) = _; simp
  | succ a =>
    have b := congrArg (fun x : ℕ => (x : ℤ)) e
    push_cast [Nat.cast_sub (by omega : 1 ≤ a+1)] at b
    simpa using b

theorem noHigh {n j : ℕ} (pos : 1 ≤ j) (big : 2*j+2 ≤ n) :
    pairs (2*j-2) + 2*j + (2*j-2) ≤ n-1+pairs (2*j-1) := by
  have a := twicePairs (2*j-2)
  have b := twicePairs (2*j-1)
  rw [Nat.cast_sub (by omega)] at a b
  push_cast at a b
  have r : (pairs (2*j-2) : ℤ) + (2*j-2 : ℤ) = pairs (2*j-1) := by linarith
  omega

theorem upEdge {n j k : ℕ} (pos : 1 ≤ j) (jk : j ≤ k) (kn : 2*k ≤ n) :
    max (n-1+pairs (2*j-1)) (j*(n-j)+pairs j) ≤
    max (n-1+pairs (2*k-1)) (k*(n-k)+pairs k) := by
  apply max_le_max
  · apply Nat.add_le_add_left
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  · exact Nat.add_le_add (by
      have h : j * (n-j) + (k-j) * (n-k-j) = k * (n-k) := by
        zify [show j ≤ n by omega,show k ≤ n by omega,show j ≤ n-k by omega,jk]
        ring
      omega) (Nat.div_le_div_right (Nat.mul_le_mul jk (by omega)))

theorem chord {n k s r d : ℕ} (hn : 2*k ≤ n) (hs : 1 ≤ s) (sl : s ≤ k)
    (rbound : r ≤ 2*(k-s)) (low : 2*d ≤ 2*s+r) (high : d+s+r ≤ 2*k) :
    pairs (2*k-s) + s*d + s*(n-2*k) + r ≤
      max (n-1+pairs (2*k-1)) (k*(n-k)+pairs k) := by
  by_cases one : s = 1
  · subst s
    apply le_max_of_le_left
    simp only [one_mul]
    omega
  have h : 3*d ≤ 2*k+s := by omega
  have a := twicePairs (2*k-s)
  have b := twicePairs (2*k-1)
  have c := twicePairs k
  rw [Nat.cast_sub (by omega)] at a b
  push_cast at a b
  have ps : 2 ≤ s := by omega
  have g : (0 : ℤ) ≤ (k-s : ℤ)*(5*s-9 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  have i : (s : ℤ)*(3*d) ≤ (s : ℤ)*(2*k+s) := by exact_mod_cast Nat.mul_le_mul_left s h
  have sr : (r : ℤ) ≤ 2*(k-s : ℤ) := by omega
  by_cases hn' : 2*n ≤ 5*k
  · apply le_max_of_le_left
    have z : (0 : ℤ) ≤ (s-1 : ℤ)*(5*k-2*n : ℤ) :=
      mul_nonneg (by omega) (by omega)
    zify [hn,show 1 ≤ n by omega]
    linarith only [a,b,g,i,sr,z]
  · apply le_max_of_le_right
    have z : (0 : ℤ) ≤ (k-s : ℤ)*(2*n-5*k : ℤ) :=
      mul_nonneg (by omega) (by omega)
    zify [hn,show k ≤ n by omega]
    linarith only [a,c,g,i,sr,z]

end IntervalCertificates.Acoustic.Capacity
