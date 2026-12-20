import IntervalCertificates.GroupEqualityCost

/- A sharp envelope at each initial group count, with an equality
   test for both the envelope and the uniform multiplicative bound. -/
namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M D F r : ℕ} {x m : ℕ → ℕ}

/-- No division is needed to test equality at a fixed initial cost. -/
theorem affineJump (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) :
    let a := groupMinimum n N M D F r x m
    let b := groupMinimum n N (M+1) D F r x m
    let Q := jumpFactor n - 1
    b ≤ a*Q+1 ∧ (b = a*Q+1 ↔ N-F-D = 2 ∧ M = a*Q) := by
  intro a b Q
  have q : 1 ≤ Q ∧ n-1 ≤ Q := by unfold Q jumpFactor; split <;> omega
  by_cases two : N-F-D = 2
  · obtain ⟨_,_,h,_⟩ := twoEndpoints t two
    have p := size 0 t.nonempty
    have next : b = M+1 := twoUnclipped t two (by omega)
    have mass : M ≤ a*Q := by
      by_cases top : M = N-F-1
      · exact (twoClipped t two (by omega) top).mp le_rfl
      have off : a = M := twoUnclipped t two (by omega)
      rw [off]
      exact Nat.le_mul_of_pos_right _ q.1
    omega
  have one : b ≤ (n-1)*a := manyRatio t size (by omega) hn
  rw [Nat.mul_comm] at one
  have strict := one.trans (Nat.mul_le_mul_left a q.2)
  omega

/-- The uniform factor is reached only from an initial cost of one.
    Both budgets here are effective minima across receivers. -/
theorem ratioEquality (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) :
    groupMinimum n N (M+1) D F r x m = jumpFactor n * groupMinimum n N M D F r x m ↔
    N-F-D = 2 ∧ N-F = jumpFactor n ∧ M = N-F-1 ∧
    (∀ q, Desired r D x m q ↔ q = N-F-1) := by
  let a := groupMinimum n N M D F r x m
  let b := groupMinimum n N (M+1) D F r x m
  let Q := jumpFactor n - 1
  have ap : 0 < a := lt_of_lt_of_le t.nonempty (Nat.le_add_right r _)
  have qp : 1 ≤ Q := by unfold Q jumpFactor; split <;> omega
  have mul : jumpFactor n * a = a*Q+a := by
    have z : jumpFactor n = Q+1 := by unfold Q; omega
    rw [z, Nat.mul_comm,Nat.mul_succ]
  obtain ⟨bd,eq⟩ := affineJump t size pos hn
  change b ≤ a*Q+1 at bd
  change b = a*Q+1 ↔ N-F-D = 2 ∧ M = a*Q at eq
  change b = jumpFactor n * a ↔ _
  rw [mul]
  constructor
  · intro high
    have one : a = 1 := by omega
    obtain ⟨two,mass⟩ := eq.mp (by omega)
    rw [one,one_mul] at mass
    obtain ⟨_,_,u,k⟩ := twoEndpoints t two
    have sz := size 0 t.nonempty
    have top : M = N-F-1 := by
      by_contra h
      have off : a = M := twoUnclipped t two (by omega)
      omega
    exact ⟨two,by unfold Q at mass; omega,top,k⟩
  rintro ⟨two,labels,top,_⟩
  have mass : M = Q := by unfold Q; omega
  have low : a ≤ 1 := (twoClipped t two (by omega) top).mpr (by rw [one_mul]; exact mass.le)
  have one : a = 1 := by omega
  have y := eq.mpr ⟨two,by rw [one,one_mul,mass]⟩
  omega

/-- The equality conditions concern the two actual minima for each
    admissible perturbation. Both exist by exactMinimum. -/
theorem scheduleEquality {d f : Bool → ℕ} {sh : Bool → Fin N → ℝ}
    (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    let K := Desired r (cap d) x m
    let B := N-cap f
    let Q := jumpFactor n - 1
    ∃ a b, 0 < a ∧
      IsLeast {g | PhysicalAt n N M g d f K sh} a ∧
      IsLeast {g | PhysicalAt n N (M+1) g d f K sh} b ∧
      b ≤ a*Q+1 ∧
      (b = a*Q+1 ↔ B-cap d = 2 ∧ M = a*Q) ∧
      (b = jumpFactor n * a ↔ B-cap d = 2 ∧ B = jumpFactor n ∧ M = B-1 ∧
        (∀ q, K q ↔ q = B-1)) := by
  intro K B Q
  have a := exactMinimum hN small t size pos hn pay
  have b := exactMinimum hN small t (M := M+1) (fun i hi => Nat.le_succ_of_le (size i hi))
    pos hn (Nat.le_succ_of_le pay)
  obtain ⟨bound,iff⟩ := affineJump t size pos hn
  exact ⟨_,_,lt_of_lt_of_le t.nonempty (Nat.le_add_right r _),a,b,bound,iff,
    ratioEquality t size pos hn⟩

end IntervalCertificates.Acoustic.Capacity
