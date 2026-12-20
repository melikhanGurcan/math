import IntervalCertificates.GroupCut

/- Exact cost states. A state with value zero is absent. Every other
   entry is one plus the maximum number of internal allowed edges. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section
open scoped Classical

variable {E Z P : Edges} {A R : Finset ℕ} {i k h m w : ℕ}

def start (R : Finset ℕ) (h : ℕ) := if R = ∅ ∧ h = 0 then 1 else 0

def advance (w v : ℕ) := if v = 0 then 0 else w + v

def options (E : Edges) (R : Finset ℕ) (i h : ℕ) :=
  R.powerset.filter fun A => Split E R i A ∧ A.card / 2 ≤ h

def table (E Z : Edges) : ℕ → Finset ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Finset ℕ → ℕ → ℕ) start fun _ prev R h =>
    if ne : R.Nonempty then
      (options E R (R.min' ne) h).sup fun A =>
        advance (inside Z A).card (prev (R \ A) (h - A.card / 2))
    else start R h

theorem advanceIff (w v m : ℕ) : m < advance w v ↔ m - w < v := by
  unfold advance
  split <;> omega

theorem strictTail (s : Split E R i A) : (R \ A).card < R.card := by
  rw [card_sdiff_of_subset s.sub]
  have a : 0 < A.card := card_pos.mpr ⟨i,s.anchor⟩
  have := card_le_card s.sub
  omega

theorem emptyValid (proper : Proper E) : Valid E ∅ ∅ := by
  refine ⟨by simp,by simp,by simp,?_⟩
  intro e he h
  obtain ⟨x,hx⟩ := proper e he
  exact (notMem_empty x (h hx)).elim

theorem emptyIff (proper : Proper E) :
    m < start ∅ h ↔ ∃ P, Valid E ∅ P ∧ cost P = h ∧ m ≤ (internalEdges Z P).card := by
  constructor
  · intro w
    simp only [start, true_and] at w
    split at w
    · exact ⟨∅,emptyValid proper,by simp [cost, *],by omega⟩
    · omega
  · rintro ⟨P,v,c,b⟩
    have eq : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A a
      obtain ⟨x,hx⟩ := (v.blocks A a).1
      exact notMem_empty x ((v.blocks A a).2 hx)
    subst P
    simp only [cost,sum_empty] at c
    simp [internalEdges] at b
    simp [start,← c,b]

theorem stepIff (ne : R.Nonempty) :
    m < table E Z (k+1) R h ↔
    ∃ A, Split E R (R.min' ne) A ∧ A.card / 2 ≤ h ∧
      m - (inside Z A).card < table E Z k (R \ A) (h - A.card / 2) := by
  change m < (if n : R.Nonempty then (options E R (R.min' n) h).sup
    (fun A => advance (inside Z A).card (table E Z k (R \ A) (h - A.card / 2)))
    else start R h) ↔ _
  rw [dif_pos ne,Finset.lt_sup_iff]
  constructor
  · rintro ⟨A,a,b⟩
    obtain ⟨_,s,c⟩ := mem_filter.mp a
    exact ⟨A,s,c,(advanceIff _ _ _).mp b⟩
  · rintro ⟨A,s,c,b⟩
    exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr s.sub,s,c⟩,(advanceIff _ _ _).mpr b⟩

theorem tableIff (mask : E ⊆ Z) (proper : Proper Z) (depth : R.card ≤ k) :
    m < table E Z k R h ↔
    ∃ P, Valid E R P ∧ cost P = h ∧ m ≤ (internalEdges Z P).card := by
  have pe : Proper E := fun e he => proper e (mask he)
  induction k generalizing R h m with
  | zero =>
    have eq : R = ∅ := card_eq_zero.mp (by omega)
    subst R
    exact emptyIff pe
  | succ k ih =>
    by_cases ne : R.Nonempty
    · rw [stepIff ne]
      constructor
      · rintro ⟨A,s,c,b⟩
        have l := strictTail s
        obtain ⟨P,v,f,g⟩ := (ih (R:=R \ A) (by omega)).mp b
        obtain ⟨fresh,j⟩ := joinBlock s v
        refine ⟨insert A P,j,?_,?_⟩
        · rw [cost,sum_insert fresh]
          unfold cost at f
          omega
        · rw [unionCount proper v]
          omega
      · rintro ⟨P,v,f,g⟩
        obtain ⟨A,a,t⟩ := v.covers _ (R.min'_mem ne)
        obtain ⟨s,u⟩ := peelBlock pe v a t
        have l := strictTail s
        have eq : cost P = A.card / 2 + cost (P.erase A) := by
          calc
            _ = cost (insert A (P.erase A)) := by rw [insert_erase a]
            _ = _ := sum_insert (notMem_erase _ _)
        refine ⟨A,s,by omega,(ih (R:=R \ A) (by omega)).mpr ⟨P.erase A,u,by omega,?_⟩⟩
        have b := unionCount (A:=A) proper u
        rw [insert_erase a] at b
        omega
    · have eq : R = ∅ := by simpa [nonempty_iff_ne_empty] using ne
      subst R
      simpa only [table, Nat.rec, dif_neg ne] using
        (emptyIff (m:=m) (h:=h) (Z:=Z) pe)

/-- One maximizing partition provides the exact edge set for the table entry. -/
theorem optimum (mask : E ⊆ Z) (proper : Proper Z) (depth : R.card ≤ k)
    (live : 0 < table E Z k R h) :
    ∃ P, Valid E R P ∧ cost P = h ∧ (internalEdges Z P).card + 1 = table E Z k R h ∧
      ∀ Q, Valid E R Q → cost Q = h → (internalEdges Z Q).card ≤ (internalEdges Z P).card := by
  obtain ⟨P,v,c,b⟩ := (tableIff (m:=table E Z k R h - 1) (h:=h) mask proper depth).mp (by omega)
  have u := (tableIff (m:=(internalEdges Z P).card) (h:=h) mask proper depth).mpr ⟨P,v,c,le_rfl⟩
  refine ⟨P,v,c,by omega,?_⟩
  intro Q a d
  have w := (tableIff (m:=(internalEdges Z Q).card) (h:=h) mask proper depth).mpr ⟨Q,a,d,le_rfl⟩
  omega

end
end IntervalCertificates.Acoustic.Capacity.Cut
