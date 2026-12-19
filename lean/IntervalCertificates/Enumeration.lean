import IntervalCertificates.Counting

namespace IntervalCertificates.Pentagons

/-- All costs of words ending in A, B and C, retaining one occurrence
    for each choice of predecessor. Equal costs are never deduplicated. -/
abbrev Lists := List ℕ × List ℕ × List ℕ

def raiseCosts (d : ℕ) (xs : List ℕ) := xs.map (fun x => x + d)

noncomputable def enumerate : ℕ → Lists
  | 0 => ([1],[1],[2])
  | m+1 =>
    let (x,y,z) := enumerate m
    (raiseCosts 2 (x ++ (y ++ z)),
     raiseCosts 2 y ++ raiseCosts 1 z,
     raiseCosts 2 x ++ raiseCosts 3 (y ++ z))

noncomputable def allCosts (m : ℕ) : List ℕ :=
  (enumerate m).1 ++ ((enumerate m).2.1 ++ (enumerate m).2.2)

/-- Every entry costs at least the first component, attained exactly
    as many times as the second component, a positive number. -/
def summarizes (xs : List ℕ) (p : Entry) : Prop :=
  (∀ x ∈ xs, p.1 ≤ x) ∧ xs.count p.1 = p.2 ∧ 0 < p.2

private theorem raisedCount (d u : ℕ) (xs : List ℕ) :
    (raiseCosts d xs).count (u+d) = xs.count u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = u
    · subst x
      simp [raiseCosts] at ih ⊢
      exact ih
    · simp [raiseCosts,h] at ih ⊢
      exact ih

variable {xs ys : List ℕ} {p q : Entry}

private theorem raised (d : ℕ) (hx : summarizes xs p) :
    summarizes (raiseCosts d xs) (appendCost d p) := by
  refine ⟨?_,(raisedCount _ _ _).trans hx.2.1,hx.2.2⟩
  intro x hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact Nat.add_le_add_right (hx.1 _ hu) d

private theorem merged (hx : summarizes xs p) (hy : summarizes ys q) :
    summarizes (xs ++ ys) (choose p q) := by
  obtain ⟨hminx,hcx,hpx⟩ := hx
  obtain ⟨hminy,hcy,hpy⟩ := hy
  unfold choose
  split
  · rename_i hl
    have nz : ys.count p.1 = 0 :=
      List.count_eq_zero_of_not_mem (fun h => (not_le.mpr hl) (hminy _ h))
    refine ⟨?_,by rw [List.count_append,hcx,nz,Nat.add_zero],hpx⟩
    intro x h
    exact (List.mem_append.mp h).elim (hminx _) (fun t => hl.le.trans (hminy _ t))
  split
  · rename_i hl
    have nz : xs.count q.1 = 0 :=
      List.count_eq_zero_of_not_mem (fun h => (not_le.mpr hl) (hminx _ h))
    refine ⟨?_,by rw [List.count_append,nz,hcy,Nat.zero_add],hpy⟩
    intro x h
    exact (List.mem_append.mp h).elim (fun t => hl.le.trans (hminx _ t)) (hminy _)
  · have eq : p.1 = q.1 := by omega
    refine ⟨?_,?_,Nat.add_pos_left hpx _⟩
    · intro x h
      exact (List.mem_append.mp h).elim (hminx _) (fun t => eq.le.trans (hminy _ t))
    · change (xs ++ ys).count p.1 = p.2 + q.2
      rw [List.count_append,hcx,eq,hcy]

private theorem scoreLists (m : ℕ) :
    summarizes (enumerate m).1 (scores m).1 ∧
    summarizes (enumerate m).2.1 (scores m).2.1 ∧
    summarizes (enumerate m).2.2 (scores m).2.2 := by
  induction m with
  | zero => simp [enumerate,scores,summarizes]
  | succ m ih =>
    obtain ⟨x,y,z⟩ := ih
    exact ⟨raised 2 (merged x (merged y z)),
           merged (raised 2 y) (raised 1 z),
           merged (raised 2 x) (raised 3 (merged y z))⟩

theorem exactEnumeration (m : ℕ) : summarizes (allCosts m) (best (scores m)) := by
  obtain ⟨x,y,z⟩ := scoreLists m
  exact merged x (merged y z)

theorem shortestCounts (q : ℕ) :
    summarizes (allCosts (3*q)) (5*q+1,2*q+2) ∧
    summarizes (allCosts (3*q+1)) (5*q+3,(q+1)*(2*q+5)) ∧
    summarizes (allCosts (3*q+2)) (5*q+4,1) := by
  obtain ⟨s,t,u⟩ := wordCounts q
  rw [← s,← t,← u]
  exact ⟨exactEnumeration _,exactEnumeration _,exactEnumeration _⟩

end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.exactEnumeration
#print axioms IntervalCertificates.Pentagons.shortestCounts
