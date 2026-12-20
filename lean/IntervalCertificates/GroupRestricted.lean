import IntervalCertificates.GroupRatio

/- Exact one-site multiplier at a prescribed number of required ordinary
labels. The maximum only needs a search over the last endpoint. -/
namespace IntervalCertificates.Acoustic.Capacity

open Finset Isolated Budget

variable {n t k y N M F D r A U V Q Q' : ℕ} {x m : ℕ → ℕ}

/-- The capacity at the largest admissible matching number. -/
def fullRoom (n t : ℕ) := active n t (t/2)

def endFactor (n t y : ℕ) :=
  let V := spare n t (t-y-2)
  1 + ((fullRoom n t + 1 - y) + V - 1) / V

def fixedFactor (n t : ℕ) := (Ico ((t+1)/2) t).sup (endFactor n t)

theorem fullRoomBase (ht : 2 ≤ t) (hn : t ≤ n) :
    n-1 ≤ fullRoom n t ∧ pairs t ≤ fullRoom n t := by
  unfold fullRoom active
  rw [if_neg (show t/2 ≠ 0 by omega),if_pos (show t ≤ 2*(t/2)+1 by omega)]
  exact ⟨le_trans (by omega : n-1 ≤ n-1 + pairs (2*(t/2)-1))
    (le_trans (le_max_left ..) (le_max_left ..)),
    (pairsMono (show t ≤ min n (2*(t/2)+1) by omega)).trans (le_max_right ..)⟩

theorem fullRoomBound (ht : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    spare n t k ≤ fullRoom n t := by
  obtain ⟨h1,h2⟩ := fullRoomBase ht hn
  refine max_le (max_le (by omega) ((pairsMono (by omega : t-1 ≤ t)).trans h2)) ?_
  have w : k*(n-k)+pairs k ≤ t/2*(n-t/2)+pairs (t/2) := by
    have e : k*(n-k)+pairs k + pairs (n-k) = pairs n := by
      rw [← Construction.addPairs,Nat.add_sub_of_le (by omega : k ≤ n)]
    have f : t/2*(n-t/2)+pairs (t/2) + pairs (n-t/2) = pairs n := by
      rw [← Construction.addPairs,Nat.add_sub_of_le (by omega : t/2 ≤ n)]
    have := pairsMono (by omega : n-t/2 ≤ n-k)
    omega
  unfold fullRoom active
  rw [if_neg (show t/2 ≠ 0 by omega),if_pos (show t ≤ 2*(t/2)+1 by omega)]
  split
  · exact Nat.zero_le _
  refine max_le (le_trans (max_le_max (Nat.add_le_add_left
    (pairsMono (by omega : 2*k-1 ≤ 2*(t/2)-1)) _) w) (le_max_left ..)) ?_
  split
  · exact (pairsMono (show min n (2*k+1) ≤ min n (2*(t/2)+1) by omega)).trans
      (le_max_right ..)
  exact Nat.zero_le _

theorem endFactor_le (ht : 2 ≤ t) :
    endFactor n t y ≤ A ↔
    1 ≤ A ∧ fullRoom n t+1 ≤ y + (A-1)*spare n t (t-y-2) := by
  have h : t-1 ≤ spare n t (t-y-2) := le_trans (le_max_left ..) (le_max_left ..)
  exact ceiling (by omega : 0 < spare n t (t-y-2))

theorem endFactorBound (ht : 2 ≤ t) (hy : (t+1)/2 ≤ y) (hyt : y < t) :
    1 ≤ fixedFactor n t ∧ fullRoom n t+1 ≤
      y+(fixedFactor n t-1)*spare n t (t-y-2) :=
  (endFactor_le ht).mp (le_sup (mem_Ico.mpr ⟨hy,hyt⟩))

/-- Charge the extra site once per run. Unused groups can each be
    replaced with A groups if their capacity changes from U to V. -/
theorem transferRoom (hr : 1 ≤ r) (hu : 0 < U) (hv : 0 < V)
    (low : 1 ≤ A) (rate : U ≤ A*V)
    (runs : ∀ i < r, room M D Q (m i) + 1 ≤
      room (M+1) D Q' (m i) + (A-1)*V) :
    optimum r (M+1) D Q' V m ≤ A * optimum r M D Q U m := by
  let g := optimum r M D Q U m
  let S := ∑ i ∈ range r, room M D Q (m i)
  let T := ∑ i ∈ range r, room (M+1) D Q' (m i)
  have step : S + r ≤ T + r*((A-1)*V) := by
    have h := sum_le_sum (s := range r) (fun i hi => runs i (mem_range.mp hi))
    simpa [sum_add_distrib,S,T] using h
  have old : r ≤ g ∧ M ≤ S+(g-r)*U :=
    (ceiling hu).mp (show optimum r M D Q U m ≤ g from le_rfl)
  have ra : r ≤ A*g := old.1.trans (Nat.le_mul_of_pos_left _ low)
  have eq : A*g-r = r*(A-1)+(g-r)*A := by
    apply Nat.sub_eq_of_eq_add
    have h : r*(A-1)+r = r*A := by rw [← Nat.mul_succ,show (A-1).succ=A by omega]
    rw [Nat.mul_comm A,add_right_comm (r*(A-1)),h,
      ← Nat.add_mul,Nat.add_sub_of_le old.1]
  apply (ceiling hv).mpr
  refine ⟨ra,?_⟩
  change M+1 ≤ T+(A*g-r)*V
  rw [eq,Nat.add_mul,← Nat.add_assoc,Nat.mul_assoc,Nat.mul_assoc]
  have := Nat.mul_le_mul_left (g-r) rate
  omega


theorem fixedRate (ht : 2 ≤ t) (hn : t ≤ n) :
    2 ≤ fixedFactor n t ∧ fullRoom n t ≤ fixedFactor n t * spare n t k := by
  obtain ⟨low,f⟩ := endFactorBound (n:=n) ht (y:=t-1) (by omega) (by omega)
  obtain ⟨large,_⟩ := fullRoomBase ht hn
  have pos : 2 ≤ fixedFactor n t := by
    by_contra! h
    rw [show fixedFactor n t-1=0 by omega,zero_mul] at f
    omega
  have z : spare n t (t-(t-1)-2) ≤ spare n t k := by
    rw [show t-(t-1)-2=0 by omega]
    have h : active n t 0 = 0 := by simp [active]
    unfold spare
    rw [h]
    omega
  have a := Nat.mul_le_mul_left (fixedFactor n t-1) z
  have b : t-1 ≤ spare n t k := le_trans (le_max_left ..) (le_max_left ..)
  have e : (fixedFactor n t-1)*spare n t k+spare n t k =
      fixedFactor n t*spare n t k := by
    rw [← Nat.succ_mul,show (fixedFactor n t-1).succ=fixedFactor n t by omega]
  exact ⟨pos,by omega⟩

/-- At fixed n,t the ratio is at most the maximum over the endpoints. -/
theorem fixedUpper (tar : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (ht : 2 ≤ N-F-D) (hn : N-F-D ≤ n) :
    groupMinimum n N (M+1) D F r x m ≤
      fixedFactor n (N-F-D) * groupMinimum n N M D F r x m := by
  let t := N-F-D
  let k := N-F-barrier N M F D r x m-1
  let j := N-F-barrier N (M+1) F D r x m-1
  let A := fixedFactor n t
  have h0 : 2 ≤ t := ht
  have hu : t-1 ≤ spare n t k := le_trans (le_max_left ..) (le_max_left ..)
  have hv : t-1 ≤ spare n t j := le_trans (le_max_left ..) (le_max_left ..)
  have cap : spare n t k ≤ fullRoom n t := fullRoomBound ht hn (barrierWidth tar size)
  obtain ⟨low,rate⟩ := fixedRate (k:=j) ht hn
  have two : 2 ≤ A := low
  apply transferRoom tar.nonempty (by omega : 0 < spare n t k)
    (by omega : 0 < spare n t j) (by omega : 1 ≤ A) (cap.trans rate)
  intro i hi
  have h := size i hi
  change room M D (active n t k) (m i)+1 ≤ room (M+1) D (active n t j) (m i)+
    (A-1)*spare n t j
  unfold room
  rw [if_neg (show M+1 ≠ D+m i by omega)]
  split
  · rename_i eq
    have z : j = t-m i-2 := by
      have last := size (r-1) (by omega)
      unfold j t barrier
      rw [if_neg (show M+1 ≠ D+m (r-1) by omega)]
      omega
    have lo : t ≤ 2*x i := tar.lo i hi
    have := tar.ordered i hi
    have y : m i < t := tar.hi i hi
    have q : active n t k ≤ spare n t k := le_max_right ..
    rw [z]
    exact le_trans (Nat.add_le_add_right (q.trans cap) 1)
      (endFactorBound ht (by omega : (t+1)/2 ≤ m i) y).2
  exact Nat.add_le_add_left (Nat.mul_pos (by omega) (by omega)) _

/-- Every term, including the maximum, can be realized by starting
    with just one group and the initial run [D+ceil(t/2),M]. -/
theorem fixedWitness (ht : 2 ≤ t) (hn : t ≤ n)
    (hy : (t+1)/2 ≤ y) (hyt : y < t) :
    let L := fullRoom n t
    let D := L-y
    let N := D+t
    let x := fun _ : ℕ => (t+1)/2
    let m := fun _ : ℕ => y
    n ≤ N ∧ groupMinimum n N L D 0 1 x m = 1 ∧
    groupMinimum n N (L+1) D 0 1 x m = endFactor n t y := by
  intro L D N x m
  have big : n-1 ≤ L := (fullRoomBase ht hn).1
  have eq : L = D+y := by unfold D;omega
  have nt : N-0-D=t := by unfold N;omega
  have on : N-0-barrier N L 0 D 1 x m-1=t/2 := by
    unfold barrier m x
    rw [if_pos eq]
    omega
  have off : N-0-barrier N (L+1) 0 D 1 x m-1=t-y-2 := by
    unfold barrier m
    rw [if_neg (show L+1 ≠ D+y by omega)]
    omega
  have pp : t-1 ≤ spare n t (t/2) := le_trans (le_max_left ..) (le_max_left ..)
  refine ⟨by omega,?_⟩
  unfold groupMinimum
  dsimp only
  rw [on,off,nt]
  constructor
  · unfold optimum
    rw [sum_range_one,show room L D (active n t (t/2)) (m 0)=L from if_pos eq,
      Nat.sub_self,zero_add,
      Nat.div_eq_of_lt (show spare n t (t/2)-1<spare n t (t/2) by omega)]
  unfold optimum
  rw [sum_range_one,show room (L+1) D (active n t (t-y-2)) (m 0)=y from
    if_neg (show L+1 ≠ D+y by omega)]
  rfl


theorem fixedAttained (ht : 2 ≤ t) (hn : t ≤ n) :
    ∃ y, ((t+1)/2 ≤ y ∧ y < t) ∧
      let M := fullRoom n t
      let D := M-y
      let N := D+t
      let K := Desired 1 D (fun _ => (t+1)/2) (fun _ => y)
      n ≤ N ∧ ∀ sh : Bool → Fin N → ℝ, (∀ s i, |sh s i| < 1) →
        let ok := fun m g => PhysicalAt n N m g (fun _ => D) (fun _ => 0) K sh
        IsLeast {g | ok M g} 1 ∧ IsLeast {g | ok (M+1) g} (fixedFactor n t) := by
  have ne : (Ico ((t+1)/2) t).Nonempty := ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨y,hy,h⟩ := exists_mem_eq_sup _ ne (endFactor n t)
  obtain ⟨lo,hi⟩ := mem_Ico.mp hy
  obtain ⟨width,a,b⟩ := fixedWitness ht hn lo hi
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
    have op : n-1 ≤ M := (fullRoomBase ht hn).1
    have size (i : ℕ) (_ : i < 1) : cap d + m i ≤ l := by rw [dc];unfold m D;omega
    have pay : (∑ i ∈ range 1, m i) ≤ l := by rw [sum_range_one];unfold m;omega
    have z := exactMinimum width small tar size (by omega) (by omega) pay
    rw [dc,fc] at z
    exact z
  have f0 := key M le_rfl
  have f1 := key (M+1) (by omega)
  change groupMinimum n N M D 0 1 x m = 1 at a
  change groupMinimum n N (M+1) D 0 1 x m = endFactor n t y at b
  rw [a] at f0
  rw [b,← h] at f1
  exact ⟨f0,f1⟩

theorem fixedSchedule {d f : Bool → ℕ} {sh : Bool → Fin N → ℝ}
    (hN : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (tar : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (pay : (∑ i ∈ range r, m i) ≤ M) :
    let K := Desired r (cap d) x m
    ∃ a b, 0 < a ∧
      IsLeast {g | PhysicalAt n N M g d f K sh} a ∧
      IsLeast {g | PhysicalAt n N (M+1) g d f K sh} b ∧
      b ≤ fixedFactor n (N-cap f-cap d) * a := by
  intro K
  have a := exactMinimum hN small tar size pos hn pay
  have b := exactMinimum hN small tar (M := M+1) (fun i hi => Nat.le_succ_of_le (size i hi))
    pos hn (Nat.le_succ_of_le pay)
  refine ⟨_,_,?_,a,b,fixedUpper tar size pos hn⟩
  exact lt_of_lt_of_le tar.nonempty (Nat.le_add_right r _)

end IntervalCertificates.Acoustic.Capacity

