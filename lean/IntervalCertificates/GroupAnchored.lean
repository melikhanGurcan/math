import IntervalCertificates.GroupComplete

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget

variable {n N M D F r g R h k q : ℕ} {x m : ℕ → ℕ} {a : Group}

/-- The smallest count a group can contribute when the global cap is removed. -/
def start (B : ℕ) (a : Group) := B - min (min B a.v / 2) a.ν

theorem interval :
    Fits N M D F a q ↔ N-F-D ≤ a.v ∧ start (N-F) a ≤ q ∧ q ≤ M ∧ q ≤ a.m+D := by
  unfold Fits Admitted start
  dsimp
  omega

theorem reaches (gr : Graph n a) (inc : N-F-D ≤ a.v) : start (N-F) a ≤ a.m+D := by
  obtain ⟨E,edges,v,net⟩ := network gr
  have u := net.big E (Subset.refl _)
  have z := (graphValid gr).2.1
  unfold start
  omega

/-- A retained group can reveal a new count even if it contributed nothing
    at size M. Its first such count is max (M+1) (start B a). -/
def Stable (N M D F h : ℕ) (a : Group) : Prop :=
  N-F-D ≤ a.v → M < a.m+D → M+h < max (M+1) (start (N-F) a)

theorem stableIff (gr : Graph n a) :
    Stable N M D F h a ↔ ∀ q, Fits N (M+h) D F a q → Fits N M D F a q := by
  constructor
  · intro u q fit
    obtain ⟨i,l,w,z⟩ := interval.mp fit
    apply interval.mpr
    by_cases eq : q ≤ M
    · exact ⟨i,l,eq,z⟩
    have := u i (by omega)
    omega
  intro u i e
  have := reaches gr i
  by_contra bad
  have := interval.mp (u (max (M+1) (start (N-F) a)) (interval.mpr (by omega)))
  omega

/-- Increasing the number of edges, incident labels and matching size
    cannot repair an obstruction. -/
theorem obstruction {b : Group} (gr : Graph n a)
    (inc : a.m ≤ b.m) (cov : a.v ≤ b.v) (mat : a.ν ≤ b.ν)
    (bad : ¬Stable N M D F h a) :
    ∃ q, M < q ∧ Fits N (M+h) D F b q := by
  rw [stableIff gr] at bad
  push Not at bad
  obtain ⟨q,ok,no⟩ := bad
  rw [interval] at ok no
  refine ⟨q,by omega,interval.mpr ?_⟩
  unfold start at *
  omega

/-- A collection of reserve slots, specified by their realized graph
    profiles, contributes no unwanted count at the new total. -/
def Fill (n N M D F R h : ℕ) (K : ℕ → Prop) : Prop :=
  ∃ a : ℕ → Group, (∀ j < R, Graph n (a j)) ∧
    (∑ j ∈ range R, (a j).m) = h ∧
    ∀ j < R, ∀ q, Fits N (M+h) D F (a j) q → K q

/-- Exact total capacity of the reserved slots. At a positive increment
    no endpoint of the old target can equal the new site cap. -/
theorem fillIff (t : Target (N-F-D) r x m) (sz : ∀ i < r, D+m i ≤ M)
    (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) (hp : 0 < h) :
    Fill n N M D F R h (Desired r D x m) ↔
    h ≤ R * spare n (N-F-D) (N-F-(M+h)-1) := by
  let j := N-F-(M+h)-1
  let U := spare n (N-F-D) j
  have z := sz (r-1) (Nat.sub_lt t.nonempty (by decide))
  have big : ∀ i < r, D+m i ≤ M+h := fun i hi => (sz i hi).trans (Nat.le_add_right _ _)
  have bar : barrier N (M+h) F D r x m = min (M+h) (N-F) := by
    rw [barrier,if_neg (by omega)]
  have jk : j = N-F-barrier N (M+h) F D r x m-1 := by
    rw [bar]; unfold j; omega
  have width : 2*j ≤ N-F-D := jk.symm ▸ barrierWidth t big
  constructor
  · rintro ⟨a,graphs,total,safe⟩
    have ext := bound pos hn width
    calc
      h = ∑ i ∈ range R, (a i).m := total.symm
      _ ≤ ∑ _i ∈ range R, U := by
        apply sum_le_sum
        intro i hi
        have gi := graphs i (mem_range.mp hi)
        have cost : (a i).m ≤ M+h := by
          have l : (a i).m ≤ ∑ y ∈ range R, (a y).m :=
            single_le_sum (f := fun y => (a y).m) (fun _ _ => Nat.zero_le _) hi
          omega
        have no : ¬Fits N (M+h) D F (a i) (barrier N (M+h) F D r x m) :=
          fun e => hole t big (safe i (mem_range.mp hi) _ e)
        exact (individual gi cost jk (by omega) (by omega) (by omega) no
          (ext.narrow _ gi) (ext.wide _ gi) ext.basic ext.dominates ext.long).1
      _ = R * U := by simp
  intro mass
  obtain ⟨y,hy,total⟩ := Capacity.allocate (g:=R) (M:=h)
    (f:=fun _ => 0) (h:=fun _ => U)
    (fun _ _ => Nat.zero_le _) (by simp) (by simpa using mass)
  have choice (i : ℕ) : ∃ b, i < R → Graph n b ∧ b.m = y i ∧
      ∀ q, Fits N (M+h) D F b q → Desired r D x m q := by
    by_cases hi : i < R
    · obtain ⟨a,p⟩ := reserve t big pos jk (supply pos hn width) (hy i hi).2
      exact ⟨a,fun _ => p⟩
    exact ⟨⟨0,0,0⟩,fun e => False.elim (hi e)⟩
  choose a ha using choice
  refine ⟨a,fun i hi => (ha i hi).1,?_,fun i hi => (ha i hi).2.2⟩
  exact (sum_congr rfl (fun i hi => (ha i (mem_range.mp hi)).2.1)).trans total

end IntervalCertificates.Acoustic.Capacity.Anchored
