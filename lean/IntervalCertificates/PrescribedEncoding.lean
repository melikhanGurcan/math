import IntervalCertificates.PrescribedSteps

namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton
variable {m k : ℕ} {P : ℕ → Prop}

/-- Encode the positions n down to 1, with two extra digits for
    every paired omission or omission followed by a selected position. -/
theorem encode (no : ¬ P 0) (n : ℕ) :
    ∃ m, m ≤ n + 2*(n/2) ∧ ∃ w : Word m, Code w P n High := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,le_rfl,_,narrow (base no)⟩
    | succ j =>
      by_cases top : P (j+1)
      · obtain ⟨m,b,w,h⟩ := ih j (by omega)
        exact ⟨m+1,by omega,_,select h top⟩
      cases j with
      | zero => exact ⟨1,by decide,_,omitOne (base no) top⟩
      | succ i =>
        obtain ⟨m,b,w,h⟩ := ih i (by omega)
        by_cases next : P (i+1)
        · exact ⟨m+4,by omega,_,narrow (reset (select h next) top)⟩
        · exact ⟨m+4,by omega,_,omitOne (reset h next) top⟩

structure Guarded (w : Word m) (P : ℕ → Prop) : Prop where
  exactRange : ∀ i k, route w i k → (i = 0 ∨ i = 1) ∧ P k
  start : ∀ k, P k → Pivot w k

theorem protect {w : Word m} {n : ℕ} (h : Code w P n High)
    (top : P n) (upper : ∀ k, P k → k ≤ n) : Guarded (gate w) P where
  exactRange := by
    intro i k r
    rcases enter r with ⟨a,e⟩ | ⟨a,e⟩
    · exact ⟨Or.inl a,(h.fromZero _ e).1⟩
    · exact ⟨Or.inr a,(h.fixed 5 (by decide) k e).symm ▸ top⟩
  start := fun k e => delay _ (delay _ (h.start k e (upper k e)))

theorem impossible : ∀ (i j : Fin 6) (b : Bool),
    stepB 0 i b j = true → (i = 0 ∨ i = 5) → j = 0 := by
  decide +kernel

theorem emptyGuard (none : ∀ k, ¬ P k) :
    Guarded (gate (put 0 (Fin.elim0 : Word 0))) P where
  exactRange := by
    intro i k r
    obtain ⟨j,h,e⟩ : ∃ j, (j = 0 ∨ j = 5) ∧ route (put 0 (Fin.elim0 : Word 0)) j k := by
      rcases enter r with ⟨_,e⟩|⟨_,e⟩
      · exact ⟨_,Or.inl rfl,e⟩
      · exact ⟨_,Or.inr rfl,e⟩
    obtain ⟨s,b,n,f,t,_⟩ := (first ..).mp e
    exact False.elim (((zeroRoute ..).mp t).1 (impossible _ _ _ f h))
  start := fun k p => False.elim (none k p)

theorem zeroEntry : ∀ (i j : Fin 6) (b : Bool),
    stepB 0 i b j = true → (j = 0 ∨ j = 1) → i = 0 ∧ b = false := by
  decide +kernel

theorem pad {w : Word m} (h : Guarded w P) : Guarded (put 0 w) P where
  exactRange := by
    intro i k r
    obtain ⟨j,b,n,f,t,rfl⟩ := (first ..).mp r
    obtain ⟨a,p⟩ := h.exactRange _ _ t
    obtain ⟨rfl,rfl⟩ := zeroEntry _ _ _ f a
    exact ⟨Or.inl rfl,by simpa using p⟩
  start := fun k p => delay _ (h.start k p)

theorem padding {w : Word m} (h : Guarded w P) {r : ℕ} (b : m ≤ r) :
    ∃ u : Word r, Guarded u P := by
  induction r,b using Nat.le_induction with
  | base => exact ⟨w,h⟩
  | succ n l ih =>
    obtain ⟨u,e⟩ := ih
    exact ⟨_,pad e⟩

def Bounded (P : ℕ → Prop) (k : ℕ) : Prop := ∀ i, P i → 1 ≤ i ∧ i ≤ k

theorem guardedWord (pos : 1 ≤ k) (b : Bounded P k) :
    ∃ w : Word (2*k + k%2), Guarded w P := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => omega
    | succ n =>
      by_cases yes : P (n+1)
      · have no : ¬ P 0 := fun p => (by omega : ¬ 1 ≤ (0 : ℕ)) (b _ p).1
        obtain ⟨m,e,w,h⟩ := encode no n
        exact padding (protect (select h yes) yes fun _ p => (b _ p).2) (by omega)
      · by_cases npos : 1 ≤ n
        · have l : Bounded P n := by
            intro i p
            have ne : i ≠ n+1 := fun g => yes (g ▸ p)
            have := b _ p
            omega
          obtain ⟨u,h⟩ := ih n (by omega) npos l
          exact padding h (by omega)
        · have none : ∀ i, ¬ P i := by
            intro i p
            have := b _ p
            exact yes ((show i = n+1 by omega) ▸ p)
          exact padding (emptyGuard none) (by omega)

end IntervalCertificates.Pentagons.Projection.Prescribed
