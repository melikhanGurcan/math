import IntervalCertificates.GroupComplete

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

def jumpFactor (n : ℕ) := if n = 3 then 4 else n

variable {n N M D F r U A g c P : ℕ} {x m : ℕ → ℕ}

/-- At least one group per run and at most U sites per group. -/
theorem payTotal {Q : ℕ} (p : 0 < U) (q : Q ≤ U)
    (h : ∀ i < r, m i ≤ U) (l : optimum r M D Q U m ≤ g) :
    r ≤ g ∧ M ≤ g*U := by
  unfold optimum at l
  obtain ⟨a,b⟩ := (ceiling p).mp l
  have total : (∑ i ∈ range r, room M D Q (m i)) ≤ r*U := by
    calc
      _ ≤ ∑ _i ∈ range r, U := by
        refine sum_le_sum fun i hi => ?_
        unfold room
        split
        · exact q
        exact h i (mem_range.mp hi)
      _ = r*U := by simp
  have step := b.trans (Nat.add_le_add_right total ((g-r)*U))
  rw [← Nat.add_mul,Nat.add_sub_of_le a] at step
  exact ⟨a,step⟩

/-- A uniform bound on the cost after adding one site. -/
theorem resize (one : 1 ≤ r) (fg : r ≤ g) (cp : c ≤ P)
    (mass : M ≤ g*U) (low : 1 ≤ A)
    (rate : U+1 ≤ (A-1)*P+c) :
    r ≤ A*g ∧ M+1 ≤ r*c + (A*g-r)*P := by
  have ag : g ≤ A*g := by simpa using Nat.mul_le_mul_right g low
  refine ⟨fg.trans ag,?_⟩
  have p : r + (g-r) = g := Nat.add_sub_of_le fg
  have z : A*g-r = (g-r)+(A-1)*g := by
    have e := Nat.add_mul (A-1) 1 g
    rw [Nat.sub_add_cancel low,one_mul] at e
    omega
  calc
    M+1 ≤ g*(U+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    _ ≤ g*((A-1)*P+c) := Nat.mul_le_mul_left g rate
    _ = g*c+(A-1)*g*P := by ring
    _ = r*c+(g-r)*c+(A-1)*g*P := by rw [← Nat.add_mul,p]
    _ ≤ r*c+(g-r)*P+(A-1)*g*P := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (g-r) cp) _) _
    _ = _ := by rw [z,Nat.add_mul,add_assoc]

/-- The one-step estimate depends on the original capacity and
    the permanent reserve P. It allows any new matching parameter. -/
theorem ratioCore (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 2 ≤ N-F-D)
    (low : 1 ≤ A)
    (rate :
      let v := N-F-D
      let k := N-F-barrier N M F D r x m-1
      spare n v k + 1 ≤ (A-1)*max (v-1) (pairs (v-1)) + (v+1)/2) :
    groupMinimum n N (M+1) D F r x m ≤ A * groupMinimum n N M D F r x m := by
  let v := N-F-D
  let k := N-F-barrier N M F D r x m-1
  let k' := N-F-barrier N (M+1) F D r x m-1
  let P := max (v-1) (pairs (v-1))
  let c := (v+1)/2
  let U := spare n v k
  let Q := active n v k
  let U' := spare n v k'
  let Q' := active n v k'
  let g := groupMinimum n N M D F r x m
  have vp : 2 ≤ v := pos
  have first : v-1 ≤ P := le_max_left ..
  have cp : c ≤ P := by unfold c; omega
  have PU : P ≤ U := le_max_left ..
  have PU' : P ≤ U' := le_max_left ..
  have h (i : ℕ) (hi : i < r) : m i ≤ U := by
    have p : m i < v := t.hi i hi
    omega
  have hl : optimum r M D Q U m ≤ g := le_rfl
  obtain ⟨fg,mass⟩ := payTotal (by omega) (le_max_right ..) h hl
  obtain ⟨a,b⟩ := resize t.nonempty fg cp mass low rate
  have total : r*c ≤ ∑ i ∈ range r, room (M+1) D Q' (m i) := by
    calc
      _ = ∑ _i ∈ range r, c := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have p := mem_range.mp hi
        have f := size i p
        have w : v ≤ 2*x i := t.lo i p
        have z := t.ordered i p
        unfold room c
        rw [if_neg (by omega : M+1 ≠ D+m i)]
        omega
  change r + ((M+1-(∑ i ∈ range r, room (M+1) D Q' (m i)))+U'-1)/U' ≤ A*g
  exact (ceiling (by omega : 0 < U')).mpr
    ⟨a,b.trans (Nat.add_le_add total (Nat.mul_le_mul_left _ PU'))⟩

end IntervalCertificates.Acoustic.Capacity
