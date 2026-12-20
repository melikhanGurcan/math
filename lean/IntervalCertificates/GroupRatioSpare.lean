import IntervalCertificates.GroupSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The three graph capacities admit a common elementary estimate
except at the smallest threshold, where a triangle can dominate. -/
namespace IntervalCertificates.Acoustic.Capacity
variable {n t k : ℕ}

theorem ratioOne (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    n-1 + pairs (2*k-1) ≤ (n-1)*(t-1) := by
  have z : pairs (2*k-1) ≤ (n-1)*(t-2) :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul (by omega) (by omega))
  calc
    _ ≤ (n-1) + (n-1)*(t-2) := Nat.add_le_add_left z _
    _ = (n-1)*(t-1) := by rw [add_comm,← Nat.mul_succ,show (t-2).succ = t-1 by omega]

theorem ratioTwo (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    k*(n-k) + pairs k ≤ (n-1)*(t-1) := by
  by_cases z : k = 0
  · subst k
    change 0*(n-0) + 0 ≤ _
    simp
  calc
    _ ≤ k*(n-k) + k*(k-1) := Nat.add_le_add_left (Nat.div_le_self _ 2) _
    _ = k*(n-1) := by rw [← Nat.mul_add,show n-k+(k-1) = n-1 by omega]
    _ ≤ (n-1)*(t-1) := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_left _ (by omega)

theorem ratioThree (pos : 3 ≤ t) (hk : 2*k ≤ t) :
    pairs (min n (2*k+1)) ≤ (n-1)*(t-1) := by
  let b := min n (2*k+1)
  have z : b*(b-1) ≤ 2*(t-1)*(n-1) :=
    Nat.mul_le_mul (by unfold b;omega) (by unfold b;omega)
  rw [show 2*(t-1)*(n-1) = (n-1)*(t-1)*2 by ring] at z
  exact (Nat.div_le_div_right z).trans_eq (Nat.mul_div_cancel _ (by decide : 0 < 2))

theorem ratioActiveThree (pos : 3 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    active n t k ≤ (n-1)*(t-1) := by
  unfold active
  split
  · exact Nat.zero_le _
  refine max_le (max_le (ratioOne (by omega) hn hk) (ratioTwo (by omega) hn hk)) ?_
  split
  · exact ratioThree pos hk
  exact Nat.zero_le _

theorem ratioSpareThree (pos : 3 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    spare n t k ≤ (n-1)*(t-1) := by
  refine max_le (max_le ?_ ?_) (ratioActiveThree pos hn hk)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul (by omega) (by omega))

theorem ratioSpareTwo (hn : 2 ≤ n) (hk : 2*k ≤ 2) :
    spare n 2 k ≤ max (n-1) (if n = 2 then 1 else 3) := by
  have p : pairs (2-1) = 0 := rfl
  unfold spare
  rw [p]
  refine max_le (by omega) ?_
  unfold active
  split
  · exact Nat.zero_le _
  refine max_le (max_le ?_ ?_) ?_
  · have u := ratioOne (t:=2) (by decide) hn hk
    rw [show 2-1 = 1 by rfl,mul_one] at u
    exact u.trans (le_max_left ..)
  · have u := ratioTwo (t:=2) (by decide) hn hk
    rw [show 2-1 = 1 by rfl,mul_one] at u
    exact u.trans (le_max_left ..)
  split
  · have y : k = 1 := by omega
    subst k
    by_cases g : n = 2
    · subst n; decide
    rw [show min n (2*1+1) = 3 by omega,show pairs 3 = 3 by rfl,if_neg g]
    exact le_max_right ..
  exact Nat.zero_le _

theorem ratioSpare (pos : 2 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    spare n t k ≤ ((if n = 3 then 4 else n)-1) * max (t-1) (pairs (t-1)) := by
  by_cases e : t = 2
  · subst t
    rw [show max (2-1) (pairs (2-1)) = 1 by rfl,mul_one]
    exact (ratioSpareTwo hn hk).trans (by split <;> split <;> omega)
  exact (ratioSpareThree (by omega) hn hk).trans
    (Nat.mul_le_mul (by split <;> omega) (le_max_left ..))

theorem ratioClique {m : ℕ} (pos : 3 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t)
    (mn : m ≤ n) (mk : m ≤ 2*k+1) :
    pairs m ≤ (n-2)*(t-1)+1 := by
  by_cases small : m ≤ 4
  · by_cases a : m = 4
    · subst m
      have z : 2*3 ≤ (n-2)*(t-1) := Nat.mul_le_mul (by omega) (by omega)
      rw [show pairs 4 = 6 by rfl]
      omega
    have z : 1*2 ≤ (n-2)*(t-1) := Nat.mul_le_mul (by omega) (by omega)
    have s : pairs m ≤ 3 := by
      change m*(m-1)/2 ≤ 3
      have u : m*(m-1) ≤ 3*2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  have q : pairs m ≤ (m-2)*(m-2)+1 := by
    obtain ⟨a,z⟩ : ∃ a, m = a+5 := ⟨m-5,by omega⟩
    change m*(m-1)/2 ≤ _
    rw [z,show a+5-1=a+4 by omega,show a+5-2=a+3 by omega]
    have r : (a+5)*(a+4) ≤ 2*((a+3)*(a+3)+1) := by nlinarith
    omega
  exact q.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _)

theorem ratioUniform (pos : 3 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    spare n t k ≤ (n-2) * max (t-1) (pairs (t-1)) + 1 := by
  have p : max (t-1) (pairs (t-1)) ≤ (n-2) * max (t-1) (pairs (t-1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine max_le (by omega) ?_
  have v : (n-2)*(t-1) ≤ (n-2) * max (t-1) (pairs (t-1)) :=
    Nat.mul_le_mul_left _ (le_max_left ..)
  refine le_trans ?_ (Nat.add_le_add_right v 1)
  unfold active
  split
  · exact Nat.zero_le _
  refine max_le (max_le ?_ ?_) ?_
  · have z : (2*k-1)*(2*k-1-1) ≤ (2*(n-2))*(t-2) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc] at z
    have c : pairs (2*k-1) ≤ (n-2)*(t-2) := by
      change (2*k-1)*(2*k-1-1)/2 ≤ _
      omega
    rw [show t-1=(t-2).succ by omega,Nat.mul_succ]
    omega
  · have z : k*(n-k) + pairs k ≤ k*(n-1) := by
      have u : pairs k ≤ k*(k-1) := Nat.div_le_self _ _
      refine (Nat.add_le_add_left u _).trans ?_
      rw [← Nat.mul_add, show n-k+(k-1)=n-1 by omega]
    have a : (k+1)*(n-2) ≤ (t-1)*(n-2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at a
    rw [Nat.mul_comm (n-2)]
    rw [show n-1=(n-2).succ by omega,Nat.mul_succ] at z
    omega
  split
  · exact ratioClique pos hn hk (min_le_left ..) (min_le_right ..)
  exact Nat.zero_le _

theorem ratioSmall (pos : 3 ≤ t) (hn : t ≤ n) (hk : 2*k ≤ t) :
    spare n t k ≤ (n-2) * max (t-1) (pairs (t-1)) + ((t+1)/2 - 1) :=
  (ratioUniform pos hn hk).trans (Nat.add_le_add_left (by omega) _)

end IntervalCertificates.Acoustic.Capacity
