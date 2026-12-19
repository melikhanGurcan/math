import IntervalCertificates.BudgetBounds

namespace IntervalCertificates.Acoustic.Isolated
open Finset Budget

/-- A graph summary. Lower bounds below need only three of its constraints. -/
structure Group where
  m : ℕ
  v : ℕ
  ν : ℕ

def Valid (n : ℕ) (a : Group) : Prop :=
  a.v ≤ n ∧ a.v ≤ 2*a.m ∧ (2 ≤ a.v → 1 ≤ a.ν)

def Fits (N M D F : ℕ) (a : Group) (q : ℕ) :=
  Admitted N M D F a.m a.v a.ν q

def Counts (g N M D F : ℕ) (a : ℕ → Group) (q : ℕ) :=
  ∃ i < g, Fits N M D F (a i) q

/-- An increasing list of r right endpoints. This also works for an
    interval starting at zero, without a predecessor convention. -/
def Ends (K : ℕ → Prop) (r : ℕ) (f : ℕ → ℕ) :=
  (∀ i < r, K (f i) ∧ ¬K (f i + 1)) ∧
  ∀ i j, i < j → j < r → f i < f j

/-- Natural subtraction truncates at zero. -/
def Enough (n N M D F r : ℕ) :=
  let t := N - F - D
  let c := (t+1)/2
  t ≤ n ∧ 4*r ≤ t+2 ∧ D+c+2*r ≤ M+2 ∧ r*(c+r) ≤ M+r

variable {g n N M D F r : ℕ} {a : ℕ → Group} {f : ℕ → ℕ}

theorem endForm (e : Ends (Counts g N M D F a) r f)
    {i : ℕ} (hi : i < r) :
    ∃ j < g, Fits N M D F (a j) (f i) ∧ f i = min M ((a j).m+D) := by
  obtain ⟨⟨j,hj,h⟩,no⟩ := e.1 i hi
  refine ⟨j,hj,h,?_⟩
  by_contra ne
  apply no
  refine ⟨j,hj,?_⟩
  unfold Fits Admitted at h ⊢
  dsimp at h ⊢
  omega

theorem prevent (v : ∀ i < g, Valid n (a i)) (over : n < N - F - D)
    (q : ℕ) : ¬Counts g N M D F a q := by
  rintro ⟨j,hj,h⟩
  have := (v j hj).1
  unfold Fits Admitted at h
  dsimp at h
  omega

theorem spacing (e : Ends (Counts g N M D F a) r f)
    {i : ℕ} (h : i+1 < r) : f i + 2 ≤ f (i+1) := by
  have lt := e.2 i (i+1) (by omega) h
  have ne : f i + 1 ≠ f (i+1) := by
    intro he
    apply (e.1 i (by omega)).2
    rw [he]
    exact (e.1 _ h).1
  omega

/-- Two different runs force the first one's endpoint below the
    left endpoint of the second. -/
theorem barrier (e : Ends (Counts g N M D F a) r f)
    (v : ∀ i < g, Valid n (a i)) {i : ℕ} (hi : i+1 < r) :
    f i + 3 ≤ N - F := by
  obtain ⟨j,hj,hq,hx⟩ := endForm e hi
  have hs := spacing e hi
  have h : ¬Fits N M D F (a j) (f i+1) :=
    fun t => (e.1 i (by omega)).2 ⟨j,hj,t⟩
  obtain ⟨k,_,_,eq⟩ := endForm e (show i < r by omega)
  have early : D ≤ f i := by omega
  have hv := (v j hj).2.2
  unfold Fits Admitted at h hq
  dsimp at h hq
  have left : f i+2 ≤ N-F-(a j).v +
      max ((N-F-(N-F-(a j).v)+1)/2) (N-F-(N-F-(a j).v)-(a j).ν) := by
    by_contra no
    apply h
    refine ⟨hq.1,?_,?_⟩
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge no)
    exact le_trans (by omega : f i+1 ≤ f (i+1)) hq.2.2
  have guard := hq.1
  clear h hq hx
  have low : f i + 2 ≤ N - F := by omega
  have big : 2 ≤ (a j).v := by omega
  have := hv big
  omega

theorem span (e : Ends (Counts g N M D F a) r f)
    (v : ∀ i < g, Valid n (a i)) (multi : 2 ≤ r)
    (i : ℕ) (hi : i < r) :
    D + (N-F-D+1)/2 + 2*i ≤ f i := by
  induction i with
  | zero =>
      obtain ⟨k,hk,h,eq⟩ := endForm e hi
      have := (v k hk).2.1
      have lt := e.2 0 1 (by omega) (by omega)
      obtain ⟨_,_,_,el⟩ := endForm e (show 1 < r by omega)
      unfold Fits Admitted at h
      dsimp at h
      omega
  | succ i ih =>
      have := ih (by omega)
      have := spacing e hi
      omega

theorem mass (r c : ℕ) :
    (∑ i ∈ range r, (c+2*i)) + r = r*(c+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [sum_range_succ]
      calc
        _ = (∑ i ∈ range r, (c+2*i)) + r + (c+2*r+1) := by omega
        _ = _ := by rw [ih]; ring

/-- Every run consumes its own group. Counting distinct site rows
    yields a second lower bound beyond the largest feasible count. -/
theorem siteBound (e : Ends (Counts g N M D F a) r f)
    (v : ∀ i < g, Valid n (a i)) (multi : 2 ≤ r)
    (total : (∑ i ∈ range g, (a i).m) = M) :
    r*((N-F-D+1)/2+r) ≤ M+r := by
  classical
  let c := (N-F-D+1)/2
  have choose (i : ℕ) : ∃ j, i < r → j < g ∧ f i = min M ((a j).m+D) := by
    by_cases hi : i < r
    · obtain ⟨j,hj,_,eq⟩ := endForm e hi
      exact ⟨j,fun _ => ⟨hj,eq⟩⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose j hj using choose
  have sub : (range r).image j ⊆ range g := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hj i (mem_range.mp hi)).1
  have inj : Set.InjOn j ↑(range r) := by
    intro i hi k hk he
    have p := mem_range.mp hi
    have q := mem_range.mp hk
    have eq := (hj i p).2
    rw [he,← (hj k q).2] at eq
    rcases lt_trichotomy i k with h|h|h
    · have := e.2 i k h q
      omega
    · exact h
    have := e.2 k i h p
    omega
  have bound : (∑ i ∈ range r, (c+2*i)) ≤ M := by
    calc
      _ ≤ ∑ i ∈ range r, (a (j i)).m := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        have := span e v multi i h
        have := (hj i h).2
        unfold c
        omega
      _ = ∑ x ∈ (range r).image j, (a x).m := (sum_image (f := fun x => (a x).m) inj).symm
      _ ≤ ∑ x ∈ range g, (a x).m := sum_le_sum_of_subset sub
      _ = M := total
  rw [← mass]
  exact Nat.add_le_add_right bound _

theorem necessary (e : Ends (Counts g N M D F a) r f)
    (v : ∀ i < g, Valid n (a i)) (multi : 2 ≤ r)
    (total : (∑ i ∈ range g, (a i).m) = M) :
    Enough n N M D F r := by
  have hi := span e v multi (r-1) (by omega)
  have lo := span e v multi (r-2) (by omega)
  have cut := barrier e v (show r-2+1 < r by omega)
  obtain ⟨_,_,_,hx⟩ := endForm e (show r-1 < r by omega)
  have small : N-F-D ≤ n := by
    by_contra h
    exact prevent v (by omega) _ (e.1 0 (by omega)).1
  exact ⟨small,by omega,by omega,siteBound e v multi total⟩

end IntervalCertificates.Acoustic.Isolated
