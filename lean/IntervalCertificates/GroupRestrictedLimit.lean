import IntervalCertificates.GroupRestricted

/- The sharp ratio over all thresholds of at least three.
   Already at threshold four the maximum is attained whenever n ≥ 4. -/
namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated

variable {n t k y : ℕ}

def manyFactor (n : ℕ) := if n = 5 then 4 else (2*n+1)/3

private theorem denseBase (ht : 5 ≤ t) :
    6 ≤ pairs (t-1) ∧ 3*(t-3) ≤ pairs (t-1) := by
  have h := pairsMono (show 4 ≤ t-1 by omega)
  rw [show pairs 4=6 by rfl] at h
  refine ⟨h,?_⟩
  let d := t-5
  have e : t-1=d+4 := by unfold d; omega
  have l : 6*(d+2) ≤ (d+4)*(d+3) := by nlinarith
  unfold pairs
  rw [e,show d+4-1=d+3 by omega,show t-3=d+2 by omega]
  omega

private theorem denseClique (ht : 5 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    pairs (min n (2*k+1)) ≤ ((n-1)/2)*pairs (t-1) := by
  have small : 2*pairs (t-1) ≤ ((n-1)/2)*pairs (t-1) :=
    Nat.mul_le_mul_right _ (by omega)
  by_cases e : t=5
  · subst t
    have b := pairsMono (show min n (2*k+1) ≤ 5 by omega)
    exact b.trans ((by decide : pairs 5 ≤ 2*pairs (5-1)).trans small)
  by_cases g : n≤6
  · have b := pairsMono (show min n (2*k+1) ≤ 6 by omega)
    have s : t=6 := by omega
    rw [s] at small ⊢
    exact b.trans ((by decide : pairs 6 ≤ 2*pairs (6-1)).trans small)
  have bound : pairs (t+1) ≤ 3*pairs (t-1) := by
    rw [Construction.nextPairs]
    have v := Construction.nextPairs (t-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at v
    have h := (denseBase ht).2
    omega
  exact (pairsMono (show min n (2*k+1) ≤ t+1 by omega)).trans
    (bound.trans (Nat.mul_le_mul_right _ (by omega)))

theorem denseRoom (ht : 5 ≤ t) (hn : t ≤ n) :
    fullRoom n t ≤ ((n-1)/2)*pairs (t-1) := by
  let s := (n-1)/2
  let k := t/2
  let P := pairs (t-1)
  have sh : 2 ≤ s := by unfold s; omega
  obtain ⟨a,b⟩ := denseBase ht
  have z : n-1 ≤ (s-1)*P := by
    have d : n-1 ≤ (s-1)*6 := by unfold s;omega
    exact d.trans (Nat.mul_le_mul_left _ a)
  have sum : (s-1)*P+P=s*P := by rw [← Nat.succ_mul,show (s-1).succ=s by omega]
  have hk : 2*k ≤ t := by unfold k;omega
  change active n t k ≤ s*P
  unfold active
  split
  · exact Nat.zero_le _
  refine max_le (max_le ?_ ?_) ?_
  · have d : pairs (2*k-1) ≤ P := pairsMono (by omega)
    omega
  · have d : 3*k ≤ P := (Nat.mul_le_mul_left 3 (show k ≤ t-3 by omega)).trans b
    calc
      _ ≤ k*(n-k) + k*(k-1) := Nat.add_le_add_left (Nat.div_le_self _ _) _
      _ = k*(n-1) := by rw [← Nat.mul_add,show n-k+(k-1)=n-1 by unfold k;omega]
      _ ≤ k*(3*s) := Nat.mul_le_mul_left _ (by unfold s;omega)
      _ = s*(3*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d
  split
  · exact denseClique ht hn hk
  exact Nat.zero_le _

theorem denseUpper (ht : 5 ≤ t) (hn : t ≤ n) :
    fixedFactor n t ≤ (n+1)/2 := by
  apply Finset.sup_le
  intro y hy
  obtain ⟨h,_⟩ := mem_Ico.mp hy
  apply (endFactor_le (by omega : 2 ≤ t)).mpr
  have b := denseRoom ht hn
  have q : pairs (t-1) ≤ spare n t (t-y-2) := le_trans (le_max_right ..) (le_max_left ..)
  have z := b.trans (Nat.mul_le_mul_left _ q)
  rw [show (n-1)/2=(n+1)/2-1 by omega] at z
  exact ⟨by omega,by omega⟩

theorem threeUpper (hn : 3 ≤ n) : fixedFactor n 3 ≤ manyFactor n := by
  apply Finset.sup_le
  intro y hy
  have : y = 2 := by have := mem_Ico.mp hy; omega
  subst y
  have v : spare n 3 (3-2-2) = 2 := rfl
  have e : fullRoom n 3 = max (n-1) 3 := by
    change active n 3 1 = _
    unfold active
    rw [if_neg (show (1:ℕ)≠0 by decide),if_pos (show 3≤2*1+1 by decide),
      show min n (2*1+1)=3 by omega,show pairs 3=3 by rfl,
      show pairs (2*1-1)=0 by rfl,one_mul]
    omega
  apply (endFactor_le (by decide : 2 ≤ 3)).mpr
  rw [v,e]
  unfold manyFactor
  split <;> omega


private theorem fourRoom (hn : 4 ≤ n) :
    fullRoom n 4 = max (max (n-1+3) (2*(n-2)+1)) (if n=4 then 6 else 10) := by
  change active n 4 2 = _
  unfold active
  rw [if_neg (show (2:ℕ)≠0 by decide),if_pos (show 4≤2*2+1 by decide),
    show pairs (2*2-1)=3 by rfl, show pairs 2=1 by rfl]
  by_cases e : n=4
  · subst n;decide
  rw [show min n (2*2+1)=5 by omega, show pairs 5=10 by rfl, if_neg e]

theorem fourExact (hn : 4 ≤ n) : fixedFactor n 4 = manyFactor n := by
  have h : endFactor n 4 2 = manyFactor n := by
    change 1+((fullRoom n 4+1-2)+3-1)/3 = _
    rw [fourRoom hn]
    unfold manyFactor
    split <;> split <;> omega
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    rw [← h]
    unfold endFactor
    rw [show 4-y-2=0 by omega,show 4-2-2=0 by rfl,show spare n 4 0=3 by rfl]
    dsimp only
    omega
  rw [← h]
  exact Finset.le_sup (mem_Ico.mpr ⟨by decide,by decide⟩)

theorem manyUpper (ht : 3 ≤ t) (hn : t ≤ n) :
    fixedFactor n t ≤ manyFactor n := by
  by_cases e : t=3
  · subst t; exact threeUpper hn
  by_cases g : t=4
  · subst t; exact (fourExact hn).le
  refine (denseUpper (by omega) hn).trans ?_
  unfold manyFactor
  split <;> omega

/-- Exact worst case over all thresholds of three or more. -/
theorem manyExact (hn : 3 ≤ n) :
    (Icc 3 n).sup (fixedFactor n) = manyFactor n := by
  refine le_antisymm (Finset.sup_le fun t ht =>
    manyUpper (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) ?_
  by_cases e : n=3
  · subst n
    have u : manyFactor 3 = endFactor 3 3 2 := by decide
    rw [u]
    have z : endFactor 3 3 2 ≤ fixedFactor 3 3 :=
      Finset.le_sup (mem_Ico.mpr ⟨by decide,by decide⟩)
    exact z.trans (Finset.le_sup (mem_Icc.mpr ⟨le_rfl,le_rfl⟩))
  rw [← fourExact (show 4 ≤ n by omega)]
  exact Finset.le_sup (mem_Icc.mpr ⟨by decide, by omega⟩)

end IntervalCertificates.Acoustic.Capacity

