import IntervalCertificates.Series
import Mathlib.Data.Nat.Choose.Basic

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

/- Decouple the binomial factors so that each application of Pascal's
   identity changes just one parameter. All sums and equations are in ℕ. -/
private def term (a b n j : ℕ) :=
  2^(n-2*j) * Nat.choose (a+j) a * Nat.choose (b+(n-2*j)) b

private def conv (a b n : ℕ) :=
  ∑ j ∈ range (n/2+1), term a b n j

private theorem firstStep (a b n : ℕ) :
    conv (a+1) b (n+2) = conv a b (n+2) + conv (a+1) b n := by
  unfold conv
  rw [show (n+2)/2+1 = (n/2+1)+1 by omega]
  rw [sum_range_succ', sum_range_succ' (fun j => term a b (n+2) j)]
  have e : ∀ j, term (a+1) b (n+2) (j+1) =
      term a b (n+2) (j+1) + term (a+1) b n j := by
    intro j
    unfold term
    rw [show n+2 - 2*(j+1) = n-2*j by omega,
      show a+1+(j+1) = (a+1+j)+1 by omega, Nat.choose_succ_succ,
      show a+(j+1) = a+1+j by omega]
    ring
  simp only [e,sum_add_distrib]
  have h : term (a+1) b (n+2) 0 = term a b (n+2) 0 := by simp [term]
  rw [h]
  omega

private theorem secondStep (a b n : ℕ) :
    conv a (b+1) (n+1) = conv a b (n+1) + 2*conv a (b+1) n := by
  unfold conv
  have e : ∀ j ∈ range (n/2+1), term a (b+1) (n+1) j =
      term a b (n+1) j + 2*term a (b+1) n j := by
    intro j hj
    have hr := mem_range.mp hj
    unfold term
    rw [show n+1-2*j = n-2*j+1 by omega,
      show b+1+(n-2*j+1) = (b+1+(n-2*j))+1 by omega, Nat.choose_succ_succ,
      show b+(n-2*j+1) = b+1+(n-2*j) by omega, pow_succ]
    ring
  have he := sum_congr rfl e
  rw [sum_add_distrib, ← mul_sum] at he
  by_cases hs : (n+1)/2 = n/2
  · rw [hs]
    exact he
  rw [show (n+1)/2 = n/2 + 1 by omega, sum_range_succ,
      sum_range_succ (fun j => term a b (n+1) j), he]
  have h : term a (b+1) (n+1) (n/2+1) = term a b (n+1) (n/2+1) := by
    simp [term,show n+1-2*(n/2+1) = 0 by omega]
  rw [h]
  omega


private theorem baseStep (n : ℕ) : conv 0 0 (n+2) = conv 0 0 n + 2^(n+2) := by
  unfold conv
  rw [show (n+2)/2+1 = (n/2+1)+1 by omega, sum_range_succ']
  have h (j : ℕ) : term 0 0 (n+2) (j+1) = term 0 0 n j := by
    simp [term, show n+2-2*(j+1) = n-2*j by omega]
  simp only [h]
  simp [term]

private theorem baseRecurrence (n : ℕ) :
    conv 0 0 (n+3) + 2 * conv 0 0 n =
      2 * conv 0 0 (n+2) + conv 0 0 (n+1) := by
  rw [baseStep (n+1), baseStep n, pow_succ 2 (n+2)]
  ring

private theorem nextRecurrence (k n : ℕ) :
    conv (k+1) (k+1) (n+3) + 2 * conv (k+1) (k+1) n =
      2 * conv (k+1) (k+1) (n+2) + conv (k+1) (k+1) (n+1) + conv k k (n+3) := by
  rw [firstStep k (k+1) (n+1), firstStep k (k+1) n, secondStep k k (n+2)]
  ring

/-- ACB blocks cannot overlap, so the coefficient below degree 3k vanishes. -/
theorem belowDegree (n k : ℕ) (h : n < 3*k) : frequency n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero => omega
    | succ k =>
      match n with
      | 0 => exact (initialFrequencies (k+1)).1
      | 1 => exact (initialFrequencies (k+1)).2.1
      | 2 => exact (initialFrequencies (k+1)).2.2
      | n+3 =>
        have e := bivariateRecurrence n (k+1)
        rw [shiftMark,ih n (by omega) k (by omega), ih n (by omega) (k+1) (by omega),
          ih (n+1) (by omega) (k+1) (by omega), ih (n+2) (by omega) (k+1) (by omega)] at e
        omega

private theorem baseFrequencies (n : ℕ) : frequency n 0 = conv 0 0 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [(initialFrequencies 0).1]; norm_num [conv,term]
    | 1 => rw [(initialFrequencies 0).2.1]; norm_num [conv,term]
    | 2 => rw [(initialFrequencies 0).2.2]; norm_num [conv,term,sum_range_succ]
    | n+3 =>
      have e := bivariateRecurrence n 0
      rw [shiftMark,ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)] at e
      have := baseRecurrence n
      omega


private theorem firstThree (k : ℕ)
    (ih : ∀ r, frequency (3*k+r) k = conv k k r) :
    frequency (3*(k+1)) (k+1) = conv (k+1) (k+1) 0 ∧
    frequency (3*(k+1)+1) (k+1) = conv (k+1) (k+1) 1 ∧
    frequency (3*(k+1)+2) (k+1) = conv (k+1) (k+1) 2 := by
  have h0 := belowDegree (3*k) (k+1) (by omega)
  have h1 := belowDegree (3*k+1) (k+1) (by omega)
  have h2 := belowDegree (3*k+2) (k+1) (by omega)
  have s : 3*(k+1) = 3*k + 3 := by omega
  rw [s]
  have zero (a b : ℕ) : conv a b 0 = 1 := by simp [conv, term]
  have one : conv (k+1) (k+1) 1 = conv k (k+1) 1 := by simp [conv, term]
  have h3 := bivariateRecurrence (3*k) (k+1)
  rw [shiftMark,h0,h1,h2,show frequency (3*k) k = 1 from (ih 0).trans (zero _ _)] at h3
  have h4 := bivariateRecurrence (3*k+1) (k+1)
  rw [shiftMark,h1,h2,ih 1] at h4
  have h5 := bivariateRecurrence (3*k+2) (k+1)
  rw [shiftMark,h2,ih 2] at h5
  have v1 := secondStep k k 0
  rw [zero] at v1
  have v2 := secondStep k k 1
  have v3 := firstStep k (k+1) 0
  rw [zero] at v3
  rw [zero]
  norm_num [Nat.add_assoc] at h3 h4 h5 v1 v2 v3 ⊢
  omega

private theorem allFrequencies (k r : ℕ) :
    frequency (3*k+r) k = conv k k r := by
  induction k generalizing r with
  | zero => simpa using baseFrequencies r
  | succ k ih =>
    have initial := firstThree k ih
    induction r using Nat.strong_induction_on with
    | h r hr =>
      match r with
      | 0 => exact initial.1
      | 1 => exact initial.2.1
      | 2 => exact initial.2.2
      | r+3 =>
        have h := bivariateRecurrence (3*(k+1)+r) (k+1)
        rw [shiftMark] at h
        have h₀ := hr r (by omega)
        have h₁ := hr (r+1) (by omega)
        have h₂ := hr (r+2) (by omega)
        have h₃ : frequency (3*(k+1)+r) k = conv k k (r+3) := by
          rw [show 3*(k+1)+r = 3*k+(r+3) by omega]
          exact ih (r+3)
        rw [h₃, Nat.add_assoc _ r 3, Nat.add_assoc _ r 2, Nat.add_assoc _ r 1, h₀, h₁, h₂] at h
        have hv := nextRecurrence k r
        omega

/-- Exact multiplicity by length and number of marked triples. -/
theorem coefficientFormula (k r : ℕ) :
    frequency (3*k+r) k =
      ∑ j ∈ range (r/2+1), 2^(r-2*j) * Nat.choose (k+j) k * Nat.choose (k+r-2*j) k := by
  rw [allFrequencies]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  unfold term
  rw [show k+r-2*j = k+(r-2*j) by omega]

end
end IntervalCertificates.Pentagons
