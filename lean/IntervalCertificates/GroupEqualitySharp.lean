import IntervalCertificates.GroupEquality

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

/-- Each positive initial group cost gives its own sharp upper envelope.
    Take a full site cap of a times the one-group capacity, one more
    required window, and two fewer drops than required windows. -/
theorem affineAttained {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    let M := a * (jumpFactor n - 1)
    let N := M+1
    ∀ sh : Bool → Fin N → ℝ, (∀ y i, |sh y i| < 1) →
    let ok := fun sites g => PhysicalAt n N sites g (fun _ => N-2) (fun _ => 0)
      (fun q => q = M) sh
    IsLeast {g | ok M g} a ∧ IsLeast {g | ok (M+1) g} (M+1) := by
  intro M N sh small ok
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
  have key (s : ℕ) (hs : M ≤ s) :
      IsLeast {g | ok s g} (groupMinimum n N s (cap d) (cap f) 1 e e) := by
    have size (i : ℕ) (_ : i < 1) : cap d + e i ≤ s := by unfold e; omega
    have pay : (∑ i ∈ range 1, e i) ≤ s := by rw [sum_range_one]; unfold e; omega
    have z := exactMinimum width small t size (by omega) (by omega) pay
    have eq : Desired 1 (cap d) e e = fun q => q = M := by
      funext j
      exact propext ((twoEndpoints t two).2.2.2 j |>.trans (by rw [top]))
    rw [eq] at z
    exact z
  have aCost : groupMinimum n N M (cap d) (cap f) 1 e e = a := by
    have costs (g : ℕ) := twoClipped (g:=g) t two hn top
    apply le_antisymm
    · exact (costs a).mpr le_rfl
    exact Nat.le_of_mul_le_mul_right ((costs _).mp le_rfl) q.1
  have bCost : groupMinimum n N (M+1) (cap d) (cap f) 1 e e = M+1 :=
    twoUnclipped t two (by omega)
  have first := key M le_rfl
  have next := key (M+1) (by omega)
  rw [aCost] at first
  rw [bCost] at next
  exact ⟨first,next⟩

end IntervalCertificates.Acoustic.Capacity
