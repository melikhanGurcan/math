import IntervalCertificates.GroupUpper

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M D F r g Q U k : ℕ} {x m : ℕ → ℕ}

theorem upper (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M) (pos : 2 ≤ N-F-D)
    (hn : N-F-D ≤ n)
    (hk : k = N-F-barrier N M F D r x m-1)
    (s : Supply n (N-F-D) k U Q)
    (pay : (∑ i ∈ range r, m i) ≤ M)
    (few : r ≤ g)
    (mass : M ≤ (∑ i ∈ range r, room M D Q (m i)) + (g-r)*U) :
    Realized n N M D F g (Desired r D x m) := by
  let l := fun i => if i < r then m i else 0
  let h := fun i => if i < r then room M D Q (m i) else U
  have order (i : ℕ) (_ : i < g) : l i ≤ h i := by
    unfold l h
    split
    next p =>
      unfold room
      split
      next eq =>
        have := s.reach (clipped t cap hk p eq).1
        have := t.hi i p
        omega
      exact le_rfl
    omega
  have suml : (∑ i ∈ range g, l i) ≤ M := by
    rw [show g = r+(g-r) by omega,sum_range_add]
    have z : (∑ i ∈ range r, l i) = ∑ i ∈ range r, m i :=
      sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [z]
    simpa [l] using pay
  have sumh : M ≤ ∑ i ∈ range g, h i := by
    rw [show g = r+(g-r) by omega,sum_range_add]
    have z : (∑ i ∈ range r, h i) = ∑ i ∈ range r, room M D Q (m i) :=
      sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [z]
    simpa [h] using mass
  obtain ⟨y,hy,total⟩ := allocate order suml sumh
  have choice (i : ℕ) : ∃ b, i < g → Graph n b ∧ b.m = y i ∧
      (∀ q, Fits N M D F b q → Desired r D x m q) ∧
      (i < r → ∀ q, D+x i ≤ q → q ≤ D+m i → Fits N M D F b q) := by
    by_cases hi : i < g
    · have z := hy i hi
      by_cases p : i < r
      · simp only [l,h,if_pos p] at z
        obtain ⟨a,gr,c,ok⟩ := service t cap pos hn hk s p z.1 z.2
        exact ⟨a,fun _ => ⟨gr,c,fun q a => ⟨i,p,(ok q).mp a⟩,
          fun _ q u v => (ok q).mpr ⟨u,v⟩⟩⟩
      simp only [l,h,if_neg p] at z
      obtain ⟨a,gr,c,ok⟩ := reserve t cap pos hk s z.2
      exact ⟨a,fun _ => ⟨gr,c,ok,fun e => False.elim (p e)⟩⟩
    exact ⟨⟨0,0,0⟩,fun e => False.elim (hi e)⟩
  choose b hb using choice
  refine ⟨b,fun i hi => (hb i hi).1,?_,?_⟩
  · rw [← total]
    exact sum_congr rfl fun i hi => (hb i (mem_range.mp hi)).2.1
  intro q
  constructor
  · rintro ⟨i,hi,hq⟩
    exact (hb i hi).2.2.1 q hq
  rintro ⟨i,hi,a,c⟩
  exact ⟨i,by omega,(hb i (by omega)).2.2.2 hi q a c⟩

def optimum (r M D Q U : ℕ) (m : ℕ → ℕ) :=
  r + ((M - (∑ i ∈ range r, room M D Q (m i))) + U - 1) / U

theorem ceiling {R : ℕ} (p : 0 < U) :
    r + ((M-R)+U-1)/U ≤ g ↔ r ≤ g ∧ M ≤ R + (g-r)*U := by
  have e : ((M-R)+U-1)/U ≤ g-r ↔ M ≤ R + (g-r)*U := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p, Nat.succ_mul]
    omega
  have := Nat.zero_le (((M-R)+U-1)/U)
  omega

/-- The exact minimum group count under explicit graph bounds and
    graph supply hypotheses. The number of groups g is fixed. -/
theorem criterion (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M) (pos : 2 ≤ N-F-D)
    (hn : N-F-D ≤ n)
    (hk : k = N-F-barrier N M F D r x m-1)
    (ext : Bound n (N-F-D) k U Q)
    (s : Supply n (N-F-D) k U Q)
    (pay : (∑ i ∈ range r, m i) ≤ M) :
    Realized n N M D F g (Desired r D x m) ↔ optimum r M D Q U m ≤ g := by
  have p := ext.long
  unfold optimum
  rw [ceiling (by omega : 0 < U)]
  exact ⟨lower t cap hk ext,fun h => upper t cap pos hn hk s pay h.1 h.2⟩

end IntervalCertificates.Acoustic.Capacity
