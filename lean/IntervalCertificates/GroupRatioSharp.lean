import IntervalCertificates.GroupRatioCore

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

theorem witnessCost {n : ℕ} (hn : 2 ≤ n) :
    let L := jumpFactor n
    groupMinimum n L (L-1) (L-2) 0 1 (fun _ => 1) (fun _ => 1) = 1 ∧
    groupMinimum n L L (L-2) 0 1 (fun _ => 1) (fun _ => 1) = L := by
  intro L
  let e := fun _ : ℕ => 1
  have l : 2 ≤ L := by unfold L jumpFactor;split <;> omega
  have t : L-0-(L-2) = 2 := by omega
  have on : L-0-barrier L (L-1) 0 (L-2) 1 e e - 1 = 1 := by
    unfold barrier e
    simp only [if_pos (show L-1=L-2+1 by omega)]
    omega
  have off : L-0-barrier L L 0 (L-2) 1 e e - 1 = 0 := by
    unfold barrier e
    simp only [if_neg (show L ≠ L-2+1 by omega)]
    omega
  have high : L-1 ≤ active n 2 1 := by
    by_cases h : n = 3
    · subst n
      decide
    unfold L jumpFactor
    rw [if_neg h]
    unfold active
    rw [if_neg (by decide : 1 ≠ 0)]
    omega
  have pos : 0 < spare n 2 1 := by unfold spare;omega
  change groupMinimum n L (L-1) (L-2) 0 1 e e = 1 ∧ groupMinimum n L L (L-2) 0 1 e e = L
  unfold groupMinimum
  dsimp only
  rw [on,off,t]
  constructor
  · unfold optimum
    rw [sum_range_one]
    have eq : room (L-1) (L-2) (active n 2 1) (e 0) = active n 2 1 :=
      if_pos (show L-1=L-2+1 by omega)
    rw [eq,Nat.sub_eq_zero_of_le high,zero_add,
      Nat.div_eq_of_lt (show spare n 2 1 - 1 < spare n 2 1 by omega)]
  unfold optimum
  rw [sum_range_one]
  have eq : room L (L-2) (active n 2 0) (e 0) = 1 :=
    if_neg (show L ≠ L-2+1 by omega)
  rw [eq,show spare n 2 0 = 1 by rfl,Nat.div_one]
  omega

/-- At the same ordinary label count and perturbation, the minimum
    rises from one to the sharp multiplier. -/
theorem ratioAttained {n : ℕ} (hn : 2 ≤ n) (sh : Bool → Fin (jumpFactor n) → ℝ)
    (small : ∀ y i, |sh y i| < 1) :
    let L := jumpFactor n
    let ok := fun M g => PhysicalAt n L M g (fun _ => L-2) (fun _ => 0)
      (fun q => q = L-1) sh
    IsLeast {g | ok (L-1) g} 1 ∧ IsLeast {g | ok L g} L := by
  intro L ok
  have width : n ≤ L := by unfold L jumpFactor;split <;> omega
  let e := fun _ : ℕ => 1
  let d := fun _ : Bool => L-2
  let f := fun _ : Bool => 0
  have dc : cap d = L-2 := by change min (L-2) (L-2) = _; exact min_self _
  have fc : cap f = 0 := by change min (0 : ℕ) 0 = _; exact min_self _
  have h : L-cap f-cap d = 2 := by omega
  have tar : Target (L-cap f-cap d) 1 e e := by
    rw [h]
    refine ⟨by decide,fun _ _ => by simp [e],fun _ _ => le_rfl,fun _ _ => by simp [e],?_⟩
    intro i j u v
    omega
  have key (M : ℕ) (hm : L-1 ≤ M) :
      IsLeast {g | ok M g} (groupMinimum n L M (L-2) 0 1 e e) := by
    have size (i : ℕ) (_ : i < 1) : cap d + e i ≤ M := by unfold e;omega
    have pay : (∑ i ∈ range 1, e i) ≤ M := by rw [sum_range_one]; unfold e;omega
    have z := exactMinimum width small tar size (by omega) (by omega) pay
    have eq : Desired 1 (cap d) e e = fun q => q = L-1 := by
      funext q
      apply propext
      constructor
      · rintro ⟨i,_,a,b⟩
        unfold e at a b
        omega
      intro a
      exact ⟨0,by decide,by unfold e;omega,by unfold e;omega⟩
    rw [eq,dc,fc] at z
    exact z
  obtain ⟨a,b⟩ := witnessCost hn
  have u := key (L-1) le_rfl
  have v := key L (by omega)
  change groupMinimum n L (L-1) (L-2) 0 1 e e = 1 at a
  change groupMinimum n L L (L-2) 0 1 e e = L at b
  rw [a] at u
  rw [b] at v
  exact ⟨u,v⟩

end IntervalCertificates.Acoustic.Capacity
