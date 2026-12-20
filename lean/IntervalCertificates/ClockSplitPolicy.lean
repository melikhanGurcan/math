import IntervalCertificates.ClockSplit

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
open Finset Stair
noncomputable section
open Row

variable {m j i : ℕ}

/- One common scan. If any exterior comparison on the left fails,
   select the first pivot row's slope. Otherwise take the second.
   The simultaneous rule resolves both families on that same scan. -/
inductive Rule
  | pair
  | group
  | both

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r x y z v : ℝ}
variable {p q : I} {rule : Rule} {F G : ℝ → ℝ → Prop}

def pick (A : Finset I) (a b s w : I → ℝ) (r : ℝ) (p q : I) : ℝ := by
  classical
  exact if ∃ u ∈ A, s u < s p ∧ upper a b s u p q > rate s w u p q*r then s p else s q

def tests (rule : Rule) (F G : ℝ → ℝ → Prop) : ℝ → ℝ → Prop :=
  match rule with
  | .pair => F
  | .group => G
  | .both => fun d t => F d t ∨ G d t

def move (rule : Rule) (A : Finset I) (a b s w : I → ℝ) (L r y : ℝ) : Prop :=
  ∃ x p q, activePair A a b s w L r x p q ∧
    batch (tests rule (cuts A a b s w p q) (family A a b s w (pick A a b s w r p q))) r y

def forcedMove (rule : Rule) (A : Finset I) (a b s w : I → ℝ) (L r y : ℝ) : Prop :=
  move rule A a b s w L r y ∧ ∀ z, move rule A a b s w L r z → z = y

theorem uniqueBatch (h : batch F r y) (g : batch F r z) : z = y := by
  obtain ⟨_,ok,d,t,c,p,e⟩ := h
  obtain ⟨_,ok',d',t',c',p',e'⟩ := g
  exact le_antisymm (le_of_mul_le_mul_left (e'.ge.trans (ok d' t' c')) p')
    (le_of_mul_le_mul_left (e.ge.trans (ok' d t c)) p)

theorem force (h : selects A a b s w L r x p q) (eq : pick A a b s w r p q = v)
    (g : batch (tests rule (cuts A a b s w p q) (family A a b s w v)) r y) :
    forcedMove rule A a b s w L r y := by
  subst v
  refine ⟨⟨x,p,q,h.1,g⟩,?_⟩
  rintro z ⟨t,u,k,e,bch⟩
  obtain ⟨_,rfl,rfl⟩ := h.2 t u k e
  exact uniqueBatch g bch

theorem combineLeft (c : batch F r y) (g : satisfies G y) :
    batch (tests .both F G) r y := by
  obtain ⟨lt,ok,d,t,h,p,e⟩ := c
  exact ⟨lt,fun i j u => Or.elim u (ok i j) (g i j),d,t,Or.inl h,p,e⟩

theorem combineRight (c : satisfies F y) (g : batch G r y) :
    batch (tests .both F G) r y := by
  obtain ⟨lt,ok,d,t,h,p,e⟩ := g
  exact ⟨lt,fun i j u => Or.elim u (c i j) (ok i j),d,t,Or.inr h,p,e⟩

/-- A route to the indicated radius, counting strict moves. -/
def route (T : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop :=
  Nat.rec (motive := fun _ => ℝ → ℝ → Prop) (fun r y => r = y)
    (fun _ tail r y => ∃ t, T r t ∧ tail t y)

theorem rises (h : move rule A a b s w L r y) : r < y := by
  obtain ⟨_,_,_,_,g⟩ := h
  exact g.1

theorem growth {k : ℕ} (h : route (move rule A a b s w L) k r y) : r ≤ y := by
  induction k generalizing r with
  | zero => exact le_of_eq h
  | succ k ih =>
    change ∃ t, move rule A a b s w L r t ∧ route (move rule A a b s w L) k t y at h
    obtain ⟨t,f,g⟩ := h
    exact (rises f).le.trans (ih g)

theorem count {n : ℕ} (forced : route (forcedMove rule A a b s w L) n r y) :
    ∀ k, route (move rule A a b s w L) k r y ↔ k = n := by
  induction n generalizing r with
  | zero =>
    change r = y at forced
    subst r
    intro k
    cases k with
    | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | succ k =>
      refine ⟨?_,fun h => (Nat.succ_ne_zero k h).elim⟩
      rintro ⟨t,f,g⟩
      exact ((rises f).not_ge (growth g)).elim
  | succ n ih =>
    change ∃ t, forcedMove rule A a b s w L r t ∧
      route (forcedMove rule A a b s w L) n t y at forced
    obtain ⟨t,f,g⟩ := forced
    intro k
    constructor
    · intro h
      cases k with
      | zero =>
        change r = y at h
        subst r
        exact ((rises f.1).not_ge (growth ((ih g n).mpr rfl))).elim
      | succ k =>
        change ∃ z, move rule A a b s w L r z ∧ route (move rule A a b s w L) k z y at h
        obtain ⟨z,hz,hk⟩ := h
        obtain rfl := f.2 z hz
        exact congrArg Nat.succ ((ih g k).mp hk)
    intro e
    subst k
    exact ⟨t,f.1,(ih g n).mpr rfl⟩

theorem unitRoute (rule : Rule) (A : Finset I) (a b s w : I → ℝ) (L : ℝ)
    (steps : ∀ j : ℕ, 1 ≤ j → j ≤ m → forcedMove rule A a b s w L ((j:ℝ)-1) j) :
    route (forcedMove rule A a b s w L) m 0 m := by
  suffices h : ∀ n k : ℕ, k+n = m → route (forcedMove rule A a b s w L) n k m by
    simpa using h m 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero => intro k e; change (k:ℝ) = m; simp [← e]
  | succ n ih =>
    intro k e
    change ∃ t, forcedMove rule A a b s w L k t ∧
      route (forcedMove rule A a b s w L) n t m
    refine ⟨↑(k+1:ℕ),?_,ih _ (by omega)⟩
    simpa using steps (k+1) (by omega) (by omega)

/-- All three lengths are exact for this common choice of scan. -/
def counts (A : Finset I) (a b s w : I → ℝ) (L U y : ℝ) (P G B : ℕ) : Prop :=
  ready A a b s w L U 0 ∧ (∀ t, restored A a b s w L U t ↔ y ≤ t) ∧
  (∀ k, route (move .pair A a b s w L) k 0 y ↔ k = P) ∧
  (∀ k, route (move .group A a b s w L) k 0 y ↔ k = G) ∧
  (∀ k, route (move .both A a b s w L) k 0 y ↔ k = B)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
