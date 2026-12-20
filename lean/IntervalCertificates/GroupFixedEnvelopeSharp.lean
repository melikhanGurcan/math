import IntervalCertificates.GroupFixedEnvelope

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n t a h y : ℕ}

theorem stepWitness (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hy : (t+1)/2 ≤ y) (hyt : y < t) :
    let M := a * fullRoom n t
    let D := M-y
    let N := D+t
    let x := fun _ : ℕ => (t+1)/2
    let m := fun _ : ℕ => y
    n ≤ N ∧ groupMinimum n N M D 0 1 x m = a ∧
    groupMinimum n N (M+h) D 0 1 x m = stepCost n t a h y := by
  intro M D N x m
  have q : n-1 ≤ fullRoom n t := (fullRoomBase ht hn).1
  have big : fullRoom n t ≤ M := Nat.le_mul_of_pos_left _ ha
  have eq : M = D+y := by unfold D;omega
  have nt : N-0-D=t := by unfold N;omega
  have on : N-0-barrier N M 0 D 1 x m-1=t/2 := by
    unfold barrier m x
    rw [if_pos eq]
    omega
  have off : N-0-barrier N (M+h) 0 D 1 x m-1=t-y-h-1 := by
    unfold barrier m
    rw [if_neg (show M+h ≠ D+y by omega)]
    omega
  have same : spare n t (t/2) = fullRoom n t :=
    le_antisymm (fullRoomBound ht hn (by omega)) (le_max_right ..)
  refine ⟨by omega,?_⟩
  unfold groupMinimum
  dsimp only
  rw [on,off,nt,same]
  constructor
  · let H := fullRoom n t
    have hp : 0 < H := by unfold H; omega
    have exactCost (g : ℕ) :
        optimum 1 M D (active n t (t/2)) H m ≤ g ↔ a ≤ g := by
      unfold optimum
      rw [sum_range_one,show room M D (active n t (t/2)) (m 0)=H from if_pos eq,
        ceiling hp]
      by_cases hg : 1 ≤ g
      · rw [add_comm H,← Nat.succ_mul,show (g-1).succ=g by omega,and_iff_right hg]
        exact ⟨fun p => Nat.le_of_mul_le_mul_right p hp,fun p => Nat.mul_le_mul_right H p⟩
      omega
    exact le_antisymm ((exactCost _).mpr le_rfl) ((exactCost _).mp le_rfl)
  unfold optimum
  rw [sum_range_one,show room (M+h) D (active n t (t-y-h-1)) (m 0)=y from
    if_neg (show M+h ≠ D+y by omega)]
  rfl

/-- Any number of added sites, any positive initial group cost.
    The extremal schedule has a single run and is robust to all
    allowed window perturbations. -/
theorem stepAttained (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    ∃ y, ((t+1)/2 ≤ y ∧ y < t) ∧
      let M := a * fullRoom n t
      let D := M-y
      let N := D+t
      let K := Desired 1 D (fun _ => (t+1)/2) (fun _ => y)
      n ≤ N ∧ ∀ sh : Bool → Fin N → ℝ, (∀ s i, |sh s i| < 1) →
        let ok := fun m g => PhysicalAt n N m g (fun _ => D) (fun _ => 0) K sh
        IsLeast {g | ok M g} a ∧ IsLeast {g | ok (M+h) g} (stepEnvelope n t a h) := by
  have ne : (Ico ((t+1)/2) t).Nonempty := ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨y,hy,best⟩ := exists_mem_eq_sup _ ne (stepCost n t a h)
  obtain ⟨lo,hi⟩ := mem_Ico.mp hy
  obtain ⟨width,base,next⟩ := stepWitness ht hn ha hh lo hi
  refine ⟨y,⟨lo,hi⟩,?_⟩
  intro M D N K
  refine ⟨width,?_⟩
  intro sh small ok
  let d := fun _ : Bool => D
  let f := fun _ : Bool => 0
  let x := fun _ : ℕ => (t+1)/2
  let m := fun _ : ℕ => y
  have dc : cap d = D := min_self _
  have fc : cap f = 0 := min_self _
  have u : N-cap f-cap d=t := by rw [dc,fc]; unfold N; omega
  have tar : Target (N-cap f-cap d) 1 x m := by
    rw [u]
    refine ⟨by decide,fun _ _ => ?_,fun _ _ => lo,fun _ _ => hi,?_⟩
    · unfold x;omega
    intro i j p q
    omega
  have key (l : ℕ) (hl : M ≤ l) : IsLeast {g | ok l g} (groupMinimum n N l D 0 1 x m) := by
    have op : n-1 ≤ M :=
      (fullRoomBase ht hn).1.trans (Nat.le_mul_of_pos_left _ ha)
    have size (i : ℕ) (_ : i < 1) : cap d + m i ≤ l := by rw [dc];unfold m D;omega
    have pay : (∑ i ∈ range 1, m i) ≤ l := by rw [sum_range_one];unfold m;omega
    have z := exactMinimum width small tar size (by omega) (by omega) pay
    rw [dc,fc] at z
    exact z
  have f0 := key M le_rfl
  have f1 := key (M+h) (by omega)
  change groupMinimum n N M D 0 1 x m = a at base
  change groupMinimum n N (M+h) D 0 1 x m = stepCost n t a h y at next
  rw [base] at f0
  rw [next,← best] at f1
  exact ⟨f0,f1⟩

/-- The upper bound compares actual minimum group counts at both
    catalogue sizes in the schedule model. -/
theorem stepSchedule {N M r : ℕ} {x m : ℕ → ℕ} {d f : Bool → ℕ}
    {sh : Bool → Fin N → ℝ}
    (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (tar : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) (hh : 1 ≤ h) :
    let K := Desired r (cap d) x m
    ∃ a b, 0 < a ∧
      IsLeast {g | PhysicalAt n N M g d f K sh} a ∧
      IsLeast {g | PhysicalAt n N (M+h) g d f K sh} b ∧
      b ≤ stepEnvelope n (N-cap f-cap d) a h := by
  intro K
  have first := exactMinimum hN small tar size pos hn pay
  have next := exactMinimum hN small tar (M := M+h)
    (fun i hi => (size i hi).trans (Nat.le_add_right M h))
    pos hn (pay.trans (Nat.le_add_right M h))
  exact ⟨_,_,lt_of_lt_of_le tar.nonempty (Nat.le_add_right r _),first,next,
    stepUpper tar size pos hn hh⟩

end IntervalCertificates.Acoustic.Capacity
