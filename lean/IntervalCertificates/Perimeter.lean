import IntervalCertificates.Pentagons

/- A closed tour of the perimeter, constructed one block at a time. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ}

/-- The edges carrying weight one half in the exhibited fractional packing. -/
def Adjacent (x y : Row m) : Prop :=
  ∃ i : Perimeter m, boundary i = {x,y}

theorem adjacencyCut {x y : Row m} (h : Adjacent x y) : Cut m {x,y} := by
  obtain ⟨i,eq⟩ := h
  rw [← eq]
  rcases i with (_|_)|i|i|i
  · exact Cut.vertical _
  · exact Cut.vertical _
  · exact Cut.across _
  · exact Cut.near _
  · exact Cut.far _

private theorem adjacentSymm : Symmetric (@Adjacent m) := by
  intro x y h
  simpa only [Adjacent, pair_comm y x] using h

private theorem pairMem {a b c d : Row m}
    (h : ({a,b} : Finset (Row m)) = {c,d}) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  have x : a ∈ ({a,b} : Finset (Row m)) := by simp
  have y : b ∈ ({a,b} : Finset (Row m)) := by simp
  rw [h] at x y
  simpa using And.intro x y

/-- For positive length the two end pairs differ and no edge is repeated. -/
theorem boundaryInjective (hm : 0 < m) :
    Function.Injective (boundary (m := m)) := by
  intro i j h
  rcases i with (_|_)|i|i|i <;> rcases j with (_|_)|j|j|j <;>
    first | rfl | (have facts := pairMem h; simp [A,B,E,Fin.ext_iff] at facts ⊢ <;> omega)

/-- The perimeter has exactly two incident edge indices at each row. -/
theorem boundaryDegree (v : Row m) :
    (univ.filter (fun i : Perimeter m => v ∈ boundary i)).card = 2 := by
  have h := boundaryLoad v
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have c : ((univ.filter (fun i : Perimeter m => v ∈ boundary i)).card : ℝ) = 2 := by
    linarith
  exact_mod_cast c

/-- Stage at which a vertex is introduced. -/
private def stage : Row m → ℕ
  | .inl i => i.val
  | .inr (.inl i) => i.val
  | .inr (.inr i) => i.val+1

private theorem stageStep (i : Fin m) (x : Row m) :
    stage x ≤ i.succ.val ↔ x = A i.succ ∨ stage x ≤ i.val ∨ x = E i ∨ x = B i.succ := by
  rcases x with j|j|j <;> simp [stage,A,B,E,Fin.ext_iff] <;> omega

/-- The partial tour runs from A to B at the current index.
    Reverse it, prepend the next A, then append the new E and B. -/
private theorem tour (j : Fin (m+1)) :
    ∃ l : List (Row m), l.head? = some (A j) ∧ l.getLast? = some (B j) ∧
      l.Nodup ∧ (∀ v : Row m, v ∈ l ↔ stage v ≤ j.val) ∧
      l.IsChain Adjacent := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨[A 0, B 0], rfl, rfl, by simp [A,B], ?_, ?_⟩
    · intro v
      rcases v with i|i|i <;> simp [A,B,stage]
    · exact List.IsChain.cons_cons ⟨.inl false,rfl⟩ (List.isChain_singleton _)
  | succ i ih =>
    obtain ⟨l,hd,tl,nd,mem,chain⟩ := ih
    have rev : l.reverse.IsChain Adjacent := List.isChain_reverse.mpr
      (chain.imp (fun _ _ h => adjacentSymm h))
    have ra : Adjacent (A i.succ) (B i.castSucc) :=
      ⟨.inr (.inl i), pair_comm _ _⟩
    have re : Adjacent (A i.castSucc) (E i) :=
      ⟨.inr (.inr (.inl i)), rfl⟩
    have rb : Adjacent (E i) (B i.succ) :=
      ⟨.inr (.inr (.inr i)), pair_comm _ _⟩
    refine ⟨[A i.succ] ++ l.reverse ++ [E i,B i.succ], rfl, ?_, ?_, ?_, ?_⟩
    · exact List.getLast?_append_of_ne_nil _ (by simp)
    · refine List.Nodup.append
        (List.Nodup.append (by simp) (List.nodup_reverse.mpr nd) ?_) (by simp [E,B]) ?_
      · simp [mem,A,stage]
      · simp [List.disjoint_cons_right, List.disjoint_singleton, mem, A,B,E,stage]
    · intro v
      rw [stageStep]
      simp [mem]
    · refine List.IsChain.append
        (List.IsChain.append (List.isChain_singleton _) rev ?_)
        (List.IsChain.cons_cons rb (List.isChain_singleton _)) ?_
      · simpa [tl] using ra
      · have last : ([A i.succ] ++ l.reverse).getLast? = some (A i.castSucc) := by
          rw [List.getLast?_append,List.getLast?_reverse,hd]
          rfl
        intro x hx y hy
        rw [last] at hx
        simp at hx hy
        subst x y
        exact re

private theorem allRows (v : Row m) : stage v ≤ (Fin.last m).val := by
  rcases v with i|i|i <;> simp [stage] <;> omega

/-- The list before the closing step is a permutation of all rows.
    The final step is exactly the other end pair. -/
theorem boundaryHamiltonian (hm : 0 < m) :
    ∃ (x : Row m) (xs : List (Row m)),
      3 ≤ (x :: xs).length ∧ (x :: xs).Nodup ∧
      (∀ y : Row m, y ∈ x :: xs) ∧ ((x :: xs) ++ [x]).IsChain Adjacent := by
  obtain ⟨l,hd,tl,nd,mem,chain⟩ := tour (Fin.last m)
  have full : ∀ v : Row m, v ∈ l := fun v => (mem v).mpr (allRows v)
  have card : l.length = (m+1)+((m+1)+m) := by
    have all : l.toFinset = univ := by ext x; simp [full]
    rw [← List.toFinset_card_of_nodup nd, all, card_univ]
    simp [Row]
  have edge : Adjacent (B (Fin.last m)) (A (Fin.last m)) :=
    ⟨.inl true,pair_comm _ _⟩
  have closed : (l ++ [A (Fin.last m)]).IsChain Adjacent :=
    chain.append (List.isChain_singleton _) (by simpa [tl] using edge)
  cases l with
  | nil => simp at hd
  | cons x xs =>
    simp at hd
    subst x
    exact ⟨_,xs,by omega,nd,full,closed⟩

private theorem reachable {l : List (Row m)} {x y : Row m}
    (hc : l.IsChain Adjacent) (hd : l.head? = some x) (hy : y ∈ l) :
    Relation.ReflTransGen Adjacent x y := by
  induction l generalizing x with
  | nil => simp at hy
  | cons a t ih =>
    simp at hd
    subst x
    rcases List.mem_cons.mp hy with rfl|h
    · exact .refl
    cases t with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hab,hb⟩ := List.isChain_cons_cons.mp hc
      exact .head hab (ih hb rfl h)

/-- Every two rows are joined by a path of perimeter edges. -/
theorem boundaryConnected (x y : Row m) :
    Relation.ReflTransGen Adjacent x y := by
  obtain ⟨l,hd,_,_,mem,chain⟩ := tour (Fin.last m)
  have reach (v : Row m) := reachable chain hd ((mem v).mpr (allRows v))
  exact (Relation.ReflTransGen.symmetric adjacentSymm (reach x)).trans (reach y)

end
end IntervalCertificates.Pentagons
