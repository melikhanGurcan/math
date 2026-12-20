import IntervalCertificates.GroupEqualitySharp

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M D F r : ℕ} {x m : ℕ → ℕ}

/-- Beyond the first extra site, each additional group pays for at least P
    sites, regardless of the new matching parameter. -/
theorem permanentReserve (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 3 ≤ N-F-D) (hn : N-F-D ≤ n)
    {h j : ℕ} (allowance : h ≤ j * max (N-F-D-1) (pairs (N-F-D-1))) :
    groupMinimum n N (M+1+h) D F r x m ≤
      (n-1) * groupMinimum n N M D F r x m + j := by
  let v := N-F-D
  let P := max (v-1) (pairs (v-1))
  let c := (v+1)/2
  let k := N-F-barrier N M F D r x m-1
  let U := spare n v k
  let g := groupMinimum n N M D F r x m
  let s := M+1+h
  let z := N-F-barrier N s F D r x m-1
  let V := spare n v z
  let W := active n v z
  have vp : 3 ≤ v := pos
  have first : v-1 ≤ P := le_max_left ..
  have cp : c ≤ P := by unfold c; omega
  have pu : P ≤ U := le_max_left ..
  have pv : P ≤ V := le_max_left ..
  have hb (i : ℕ) (hi : i < r) : m i ≤ U := by
    have e : m i < v := t.hi i hi
    omega
  have base : optimum r M D (active n v k) U m ≤ g := le_rfl
  obtain ⟨fg,mass⟩ := payTotal (by omega) (le_max_right ..) hb base
  have rate : U+1 ≤ (n-1-1)*P+c := by
    have hz : U ≤ (n-2)*P+1 := ratioUniform pos hn (barrierWidth t size)
    rw [show n-1-1=n-2 by omega]
    have two : 2 ≤ c := by unfold c; omega
    omega
  obtain ⟨l,b⟩ := resize t.nonempty fg cp mass (by omega : 1 ≤ n-1) rate
  have total : r*c ≤ ∑ i ∈ range r, room s D W (m i) := by
    calc
      _ = ∑ _i ∈ range r, c := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have p := mem_range.mp hi
        have w : v ≤ 2*x i := t.lo i p
        have := size i p
        have := t.ordered i p
        unfold room c s
        rw [if_neg (by omega : M+1+h ≠ D+m i)]
        omega
  change r + ((s-(∑ i ∈ range r, room s D W (m i)))+V-1)/V ≤ (n-1)*g+j
  refine (ceiling (by omega : 0 < V)).mpr ⟨by omega, ?_⟩
  apply le_trans _ (Nat.add_le_add total (Nat.mul_le_mul_left _ pv))
  rw [show (n-1)*g+j-r = (n-1)*g-r+j by omega, Nat.add_mul, ← add_assoc]
  exact Nat.add_le_add b allowance

/-- Exact sharp envelope at every positive horizon, with fixed initial minimum. -/
theorem horizon (t : Target (N-F-D) r x m)
    (size : ∀ i < r, D+m i ≤ M) (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n)
    {h : ℕ} (hp : 0 < h) :
    let a := groupMinimum n N M D F r x m
    let b := groupMinimum n N (M+h) D F r x m
    let Q := jumpFactor n - 1
    b ≤ a*Q+h ∧ (b = a*Q+h ↔ N-F-D = 2 ∧ M = a*Q) := by
  intro a b Q
  by_cases two : N-F-D = 2
  · obtain ⟨_,_,e,_⟩ := twoEndpoints t two
    have := size 0 t.nonempty
    have init : groupMinimum n N (M+1) D F r x m = M+1 := twoUnclipped t two (by omega)
    have last : b = M+h := twoUnclipped t two (by omega)
    have step : groupMinimum n N (M+1) D F r x m ≤ a*Q+1 :=
      (affineJump t size pos hn).1
    omega
  have v : 1 ≤ max (N-F-D-1) (pairs (N-F-D-1)) := by omega
  have u := permanentReserve t size (by omega) hn (h:=h-1) (j:=h-1)
    (Nat.le_mul_of_pos_right _ v)
  rw [show M+1+(h-1) = M+h by omega,Nat.mul_comm] at u
  have q : n-1 ≤ Q := by unfold Q jumpFactor; split <;> omega
  have strict : b ≤ a*Q+(h-1) := u.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a q) _)
  omega

end IntervalCertificates.Acoustic.Capacity
