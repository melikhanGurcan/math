import IntervalCertificates.IsolatedInverse

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n N M F D r g q H U Q k : ℕ} {a : Group} {x m : ℕ → ℕ}

def barrier (N M F D r : ℕ) (x m : ℕ → ℕ) :=
  if M = D + m (r-1) then D + x (r-1) - 1 else min M (N-F)

theorem hole (t : Target (N-F-D) r x m) (cap : ∀ i < r, D + m i ≤ M) :
    ¬Desired r D x m (barrier N M F D r x m) := by
  have u := t.nonempty
  have z := t.hi (r-1) (by omega)
  have v := cap (r-1) (by omega)
  rintro ⟨i,hi,lo,up⟩
  unfold barrier at lo up
  by_cases h : i = r-1
  · subst i
    have := t.lo (r-1) (by omega)
    by_cases eq : M = D + m (r-1)
    · rw [if_pos eq] at lo
      omega
    rw [if_neg eq] at up
    omega
  have := t.gaps i (r-1) (by omega) (by omega)
  have := t.ordered (r-1) (by omega)
  split at up <;> omega

theorem twice (h : Graph n a) : 2*a.ν ≤ a.v := by
  obtain ⟨f,T,_,_,_,v,p,num⟩ := h
  have le := card_le_card (biUnion_subset_biUnion_of_subset_left f p.1)
  rw [v,p.2.1,num] at le
  omega

/-- A forbidden count H implies a bound on the matching number,
    except when the total site cap itself gives an adequate bound. -/
theorem capOrPairs (gr : Graph n a) (small : a.m ≤ M) (inc : N-F-D ≤ a.v)
    (hk : k = N-F-H-1) (cut : H ≤ M) (top : H ≤ N-F)
    (low : H < N-F → M < N-F) (paid : H ≤ a.m+D)
    (no : ¬Fits N M D F a H) :
    a.ν ≤ k ∨ a.m ≤ 2*k := by
  have := twice gr
  by_contra bad
  push Not at bad
  apply no
  unfold Fits Admitted
  dsimp
  by_cases u : H < N-F
  · have := low u
    omega
  omega

/-- Single-site-cost bound for every group, including those with no
    feasible counts. Q is the graph edge bound for matching size k. -/
theorem individual (gr : Graph n a) (small : a.m ≤ M)
    (hk : k = N-F-H-1) (cut : H ≤ M) (top : H ≤ N-F)
    (low : H < N-F → M < N-F)
    (no : ¬Fits N M D F a H)
    (short : a.v < N-F-D → a.m ≤ U)
    (bound : N-F-D ≤ a.v → a.ν ≤ k → a.m ≤ Q)
    (wide : 0 < k → n ≤ Q+1) (u : Q ≤ U) (p : N-F-D ≤ U+1) :
    a.m ≤ U ∧ (H ≤ a.m+D → N-F-D ≤ a.v → a.m ≤ Q) := by
  have b (h : H ≤ a.m+D) (i : N-F-D ≤ a.v) : a.m ≤ Q := by
    rcases capOrPairs gr small i hk cut top low h no with l|l
    · exact bound i l
    by_cases e : a.ν ≤ k
    · exact bound i e
    have := twice gr
    have := (graphValid gr).1
    by_cases lowk : 0 < k
    · have := wide lowk
      omega
    omega
  refine ⟨?_,b⟩
  by_cases i : a.v < N-F-D
  · exact short i
  by_cases h : H ≤ a.m+D
  · exact (b h (by omega)).trans u
  omega

/-- Any subgraph of an active extremal graph can serve as extra
    capacity. It never creates a count below the last target run. -/
theorem safe (t : Target (N-F-D) r x m)
    (cap : ∀ i < r, D + m i ≤ M)
    (thin : a.ν ≤ N-F-barrier N M F D r x m-1)
    (fit : Fits N M D F a q) (v : 2 ≤ a.v → 1 ≤ a.ν)
    (pos : 2 ≤ N-F-D) : Desired r D x m q := by
  have u := t.nonempty
  have w := cap (r-1) (by omega)
  have z := t.lo (r-1) (by omega)
  unfold Fits Admitted at fit
  dsimp at fit
  have := v (by omega)
  unfold barrier at thin
  split at thin
  · exact ⟨r-1,by omega,by omega,by omega⟩
  omega

/-- Exact feasibility of a last group expanded at fixed matching
    number. The number of incident labels can grow. -/
theorem expanded {u : ℕ} (pos : 2 ≤ N-F-D) (lo : N-F-D ≤ 2*u)
    (hi : u < N-F-D) (inc : N-F-D ≤ a.v)
    (pairs : a.ν = N-F-D-u) (full : M ≤ a.m+D) :
    Fits N M D F a q ↔ D+u ≤ q ∧ q ≤ M := by
  unfold Fits Admitted
  dsimp
  omega

end IntervalCertificates.Acoustic.Capacity
