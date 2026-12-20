import IntervalCertificates.GroupHorizon

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

/-- One choice of budgets and windows realizes the sharp bound simultaneously
    at every positive horizon. Designs at different site totals can differ. -/
theorem allHorizons {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    let M := a * (jumpFactor n - 1)
    let N := M+1
    ∀ sh : Bool → Fin N → ℝ, (∀ y i, |sh y i| < 1) →
    let ok := fun sites g => PhysicalAt n N sites g (fun _ => N-2) (fun _ => 0)
      (fun q => q = M) sh
    IsLeast {g | ok M g} a ∧ ∀ h : ℕ, 0 < h → IsLeast {g | ok (M+h) g} (M+h) := by
  intro M N sh small ok
  refine ⟨(affineAttained hn ha sh small).1, ?_⟩
  intro h hp
  have q : 0 < jumpFactor n-1 ∧ n-1 ≤ jumpFactor n-1 := by
    unfold jumpFactor
    split <;> omega
  have big : jumpFactor n-1 ≤ M := Nat.le_mul_of_pos_left _ ha
  have width : n ≤ N := by unfold N; omega
  let e := fun _ : ℕ => 1
  let d := fun _ : Bool => N-2
  let f := fun _ : Bool => 0
  have dc : cap d = N-2 := by change min (N-2) (N-2) = _; exact min_self _
  have fc : cap f = 0 := by change min (0 : ℕ) 0 = _; exact min_self _
  have two : N-cap f-cap d = 2 := by omega
  have top : M = N-cap f-1 := by unfold N; omega
  have t : Target (N-cap f-cap d) 1 e e := by
    rw [two]
    refine ⟨by decide,fun _ _ => by simp [e],fun _ _ => le_rfl,fun _ _ => by simp [e],?_⟩
    intro i j u v
    omega
  have eq : Desired 1 (cap d) e e = fun u => u = M := by
    funext j
    exact propext ((twoEndpoints t two).2.2.2 j |>.trans (by rw [top]))
  have size (i : ℕ) (_ : i < 1) : cap d + e i ≤ M+h := by unfold e; omega
  have pay : (∑ i ∈ range 1, e i) ≤ M+h := by rw [sum_range_one]; unfold e; omega
  have z := exactMinimum width small t size (by omega) (by omega) pay
  rw [eq, twoUnclipped t two (by omega : N-cap f ≤ M+h)] at z
  exact z

theorem scheduleHorizons {n N M r : ℕ} {x m : ℕ → ℕ}
    {d f : Bool → ℕ} {sh : Bool → Fin N → ℝ}
    (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    let K := Desired r (cap d) x m
    let Q := jumpFactor n - 1
    ∃ a, 0 < a ∧ IsLeast {g | PhysicalAt n N M g d f K sh} a ∧
      ∀ h : ℕ, 0 < h → ∃ b, IsLeast {g | PhysicalAt n N (M+h) g d f K sh} b ∧
        b ≤ a*Q+h ∧ (b = a*Q+h ↔ N-cap f-cap d = 2 ∧ M = a*Q) := by
  intro K Q
  refine ⟨_,?_,exactMinimum hN small t size pos hn pay,?_⟩
  · exact lt_of_lt_of_le t.nonempty (Nat.le_add_right r _)
  intro h hp
  have endSize (i : ℕ) (hi : i < r) := (size i hi).trans (Nat.le_add_right M h)
  exact ⟨_,exactMinimum hN small t endSize pos hn (pay.trans (Nat.le_add_right M h)),
    horizon t size pos hn hp⟩

end IntervalCertificates.Acoustic.Capacity
