import IntervalCertificates.PrescribedPivot

namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton
variable {m : ℕ} {w : Word m} {n : ℕ} {P : ℕ → Prop} {i : Fin 6}

theorem twoHigh : ∀ (i j : Fin 6) (b : Bool),
    (i = 0 ∨ 4 ≤ i) → stepB 2 i b j = true →
      (i = 0 ∧ b = false ∧ j = 0) ∨ (b = true ∧ 4 ≤ j) := by
  decide +kernel

theorem twoReach : ∀ i, stepB 2 i true 4 = true := by decide +kernel

theorem sixHigh : ∀ (i j : Fin 6) (b : Bool),
    (i = 0 ∨ 4 ≤ i) → stepB 6 i b j = true →
      (i = 0 ∧ b = false ∧ j = 0) ∨ (b = true ∧ j ≠ 0) := by
  decide +kernel

theorem sixReach : ∀ i, i ≠ 0 → stepB 6 i true 1 = true := by decide +kernel

theorem sixAbsent : ∀ (j : Fin 6) (b : Bool),
    stepB 6 0 b j = true → b = false ∧ j = 0 := by decide +kernel

theorem sixEntry : ∀ (i : Fin 6) (b : Bool), i ≠ 0 →
    stepB 6 i b 0 = false ∧ (stepB 6 i b 1 = true → b = true) := by
  decide +kernel

theorem pairTest : ∀ (i j k : Fin 6) (b c : Bool),
    stepB 2 i b j = true → stepB 0 j c k = true →
    b = false ∧ c = false ∧ ((i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 5)) := by
  decide +kernel

def gate (w : Word m) := put 2 (put 0 w)

theorem enter {k : ℕ} (h : route (gate w) i k) :
    (i = 0 ∧ route w 0 k) ∨ (i = 1 ∧ route w 5 k) := by
  obtain ⟨j,b,l,e,t,rfl⟩ := (first ..).mp h
  obtain ⟨q,c,r,f,g,rfl⟩ := (first ..).mp t
  obtain ⟨rfl,rfl,u⟩ := pairTest _ _ _ _ _ e f
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,by simpa using g⟩
  · exact Or.inr ⟨rfl,by simpa using g⟩

theorem idle {k : ℕ} (a : Fin 7) (h : route w 0 k) :
    route (put a w) 0 k :=
  (first ..).mpr ⟨0,false,k,(dormant a _).mpr rfl,h,by simp⟩

theorem presentGate {k : ℕ} (h : route w 5 k) : route (gate w) 1 k := by
  refine (first ..).mpr ⟨3,false,k,by decide,?_,by simp⟩
  exact (first ..).mpr ⟨5,false,k,by decide,h,by simp⟩

/-- A suffix is read from zero or an allowed positive state. The
    suffix length in positions can differ from the digit length. -/
structure Code (w : Word m) (P : ℕ → Prop) (n : ℕ) (input : Fin 6 → Prop) : Prop where
  fromZero : ∀ k, route w 0 k → P k ∧ k ≤ n
  start : ∀ k, P k → k ≤ n → Pivot w k
  fixed : ∀ i, input i → ∀ k, route w i k → k = n
  reach : ∀ i, input i → route w i n

abbrev High (i : Fin 6) := 4 ≤ i
abbrev Alive (i : Fin 6) := i ≠ 0

theorem narrow (h : Code w P n Alive) : Code w P n High where
  fromZero := h.fromZero
  start := h.start
  fixed := fun i hi => h.fixed i (by unfold High at hi; unfold Alive; omega)
  reach := fun i hi => h.reach i (by unfold High at hi; unfold Alive; omega)

theorem base (no : ¬ P 0) : Code (Fin.elim0 : Word 0) P 0 Alive where
  fromZero := by
    intro k e
    exact False.elim (((zeroRoute ..).mp e).1 rfl)
  start := by
    intro k e l
    exact False.elim (no ((show k = 0 by omega) ▸ e))
  fixed := fun _ _ _ h => ((zeroRoute ..).mp h).2
  reach := fun _ hi => (zeroRoute ..).mpr ⟨hi,rfl⟩

/-- One selected position. -/
theorem select (h : Code w P n High) (yes : P (n+1)) :
    Code (put 2 w) P (n+1) High where
  fromZero := by
    intro k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    rcases twoHigh _ _ _ (Or.inl rfl) e with ⟨_,rfl,rfl⟩|⟨rfl,hj⟩
    · have := h.fromZero _ s
      simpa using And.intro this.1 (Nat.le_succ_of_le this.2)
    · rw [h.fixed _ hj _ s, Bool.toNat_true, Nat.add_comm]
      exact ⟨yes,le_rfl⟩
  start := by
    intro k p l
    by_cases a : k ≤ n
    · exact delay _ (h.start _ p a)
    rw [show k = 1 + n by omega]
    refine firstPivot ⟨4,twoReach _,h.reach 4 (by decide)⟩ ?_
    intro j d e s
    rcases twoHigh _ _ _ (Or.inl rfl) e with ⟨_,f,_⟩|⟨_,hj⟩
    · contradiction
    exact h.fixed _ hj _ s
  fixed := by
    intro i hi k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    rcases twoHigh _ _ _ (Or.inr hi) e with ⟨rfl,_,_⟩|⟨rfl,hj⟩
    · exact False.elim (by exact (by decide : ¬ High 0) hi)
    rw [h.fixed _ hj _ s, Bool.toNat_true, Nat.add_comm]
  reach := fun i _ => (first ..).mpr ⟨4,true,n,twoReach i,h.reach 4 (by decide),by simp [Nat.add_comm]⟩

/-- One omitted position followed by a suffix accepting any positive state. -/
theorem omitOne (h : Code w P n Alive) (no : ¬ P (n+1)) :
    Code (put 6 w) P (n+1) High where
  fromZero := by
    intro k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    obtain ⟨rfl,rfl⟩ := sixAbsent _ _ e
    have := h.fromZero _ s
    simpa using And.intro this.1 (Nat.le_succ_of_le this.2)
  start := by
    intro k p l
    have ne : k ≠ n+1 := fun e => no (e ▸ p)
    exact delay _ (h.start _ p (by omega))
  fixed := by
    intro i hi k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    rcases sixHigh _ _ _ (Or.inr hi) e with ⟨rfl,_,_⟩|⟨rfl,hj⟩
    · exact False.elim ((by decide : ¬ High 0) hi)
    rw [h.fixed _ hj _ s, Bool.toNat_true, Nat.add_comm]
  reach := by
    intro i hi
    have nz : i ≠ 0 := by unfold High at hi; omega
    exact (first ..).mpr ⟨1,true,n,sixReach i nz,h.reach 1 (by decide),by simp [Nat.add_comm]⟩

/-- The gate after a 6 forces that 6 to spend exactly one extra
    weight whenever the input is present. -/
theorem reset (h : Code w P n High) (no : ¬ P (n+1)) :
    Code (put 6 (gate w)) P (n+1) Alive where
  fromZero := by
    intro k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    obtain ⟨rfl,rfl⟩ := sixAbsent _ _ e
    rcases enter s with ⟨_,t⟩|⟨abs,_⟩
    · have := h.fromZero _ t
      simpa using And.intro this.1 (Nat.le_succ_of_le this.2)
    · contradiction
  start := by
    intro k p l
    have ne : k ≠ n+1 := fun e => no (e ▸ p)
    exact delay _ (delay _ (delay _ (h.start _ p (by omega))))
  fixed := by
    intro i hi k r
    obtain ⟨j,b,l,e,s,rfl⟩ := (first ..).mp r
    rcases enter s with ⟨rfl,_⟩|⟨rfl,t⟩
    · rw [(sixEntry _ _ hi).1] at e
      contradiction
    rw [(sixEntry _ _ hi).2 e,h.fixed 5 (by decide) _ t, Bool.toNat_true, Nat.add_comm]
  reach := fun i hi => (first ..).mpr
    ⟨1,true,n,sixReach i hi,presentGate (h.reach 5 (by decide)),by simp [Nat.add_comm]⟩

end IntervalCertificates.Pentagons.Projection.Prescribed
