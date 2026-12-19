import IntervalCertificates.GroupLower

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

/-- Graph constructions needed for sufficiency. The last alternative
    allows duplicate pairs or paths on just two or three labels. -/
structure Supply (n t k U Q : ℕ) : Prop where
  reach : 0 < k → t ≤ Q+1
  extend : 0 < k → ∀ e, t-k ≤ e → e ≤ Q →
    ∃ b, Graph n b ∧ b.m = e ∧ t ≤ b.v ∧ b.ν = k
  spare : ∀ e, e ≤ U → ∃ b, Graph n b ∧ b.m = e ∧
    (b.v < t ∨ b.ν ≤ k ∨ (t ≤ 3 ∧ b.m+1 = t ∧ b.v = t ∧ b.ν = 1))

variable {n N M D F r g Q U k : ℕ} {x m : ℕ → ℕ}

/-- Fill a finite list of integer intervals to a prescribed sum. -/
theorem allocate {f h : ℕ → ℕ} (order : ∀ i < g, f i ≤ h i)
    (lo : (∑ i ∈ range g, f i) ≤ M)
    (hi : M ≤ ∑ i ∈ range g, h i) :
    ∃ y : ℕ → ℕ, (∀ i < g, f i ≤ y i ∧ y i ≤ h i) ∧
      (∑ i ∈ range g, y i) = M := by
  induction g generalizing M with
  | zero => exact ⟨f,by simp,le_antisymm lo (by simp at hi; simp [hi])⟩
  | succ g ih =>
    rw [sum_range_succ] at lo hi
    let z := min (h g) (M - ∑ i ∈ range g, f i)
    have b := order g (by omega)
    have cmp : (∑ i ∈ range g, f i) ≤ ∑ i ∈ range g, h i :=
      sum_le_sum fun i hi => order i (by have := mem_range.mp hi; omega)
    obtain ⟨y,hy,sum⟩ := ih (M := M-z) (fun i h => order i (by omega))
      (by unfold z; omega) (by unfold z; omega)
    refine ⟨fun i => if i = g then z else y i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i
        unfold z
        omega
      exact hy i (by omega)
    rw [sum_range_succ,if_pos rfl]
    have key : (∑ i ∈ range g, if i = g then z else y i) = M-z := by
      rw [← sum]
      exact sum_congr rfl fun i hi => if_neg (mem_range.mp hi).ne
    rw [key]
    unfold z
    omega

theorem clipped (t : Target (N-F-D) r x m) (cap : ∀ i < r, D + m i ≤ M)
    (hk : k = N-F-barrier N M F D r x m-1)
    {i : ℕ} (h : i < r) (eq : M = D+m i) :
    0 < k ∧ k = N-F-D-x i := by
  have u := t.nonempty
  have p := t.hi i h
  have o := t.ordered i h
  have l := t.lo i h
  have b := cap (r-1) (by omega)
  have j : i = r-1 := by
    by_contra ne
    have := t.gaps i (r-1) (by omega) (by omega)
    have := t.ordered (r-1) (by omega)
    omega
  subst i
  unfold barrier at hk
  rw [if_pos eq] at hk
  omega

theorem service (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M) (pos : 2 ≤ N-F-D)
    (hn : N-F-D ≤ n)
    (hk : k = N-F-barrier N M F D r x m-1)
    (s : Supply n (N-F-D) k U Q)
    {i e : ℕ} (h : i < r) (l : m i ≤ e) (u : e ≤ room M D Q (m i)) :
    ∃ b, Graph n b ∧ b.m = e ∧
      ∀ q, Fits N M D F b q ↔ D+x i ≤ q ∧ q ≤ D+m i := by
  have v := t.ordered i h
  unfold room at u
  split at u
  next eq =>
    obtain ⟨kp,p⟩ := clipped t cap hk h eq
    have b := t.hi i h
    obtain ⟨a,gr,c,inc,match'⟩ := s.extend kp e (by omega) u
    refine ⟨a,gr,c,fun q => ?_⟩
    rw [← eq]
    exact expanded (u := x i) (by omega) (t.lo i h) (by omega) inc (match'.trans p) (by omega)
  next =>
    exact ⟨_,crossGraph hn (t.hi i h) v (t.lo i h),by dsimp; omega,
      fun _ => intervalFits (t.lo i h) v (t.hi i h) (cap i h)⟩

theorem reserve (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M) (pos : 2 ≤ N-F-D)
    (hk : k = N-F-barrier N M F D r x m-1)
    (s : Supply n (N-F-D) k U Q)
    {e : ℕ} (u : e ≤ U) :
    ∃ b, Graph n b ∧ b.m = e ∧
      ∀ q, Fits N M D F b q → Desired r D x m q := by
  obtain ⟨b,gr,c,why⟩ := s.spare e u
  refine ⟨b,gr,c,fun q h => ?_⟩
  rcases why with w|w|w
  · unfold Fits Admitted at h
    dsimp at h
    omega
  · exact safe t cap (w.trans hk.le) h (graphValid gr).2.2 pos
  have := t.nonempty
  have lo := t.lo 0 (by omega)
  have mid := t.ordered 0 (by omega)
  have hi := t.hi 0 (by omega)
  refine ⟨0,by omega,?_⟩
  unfold Fits Admitted at h
  dsimp at h
  omega

end IntervalCertificates.Acoustic.Capacity
