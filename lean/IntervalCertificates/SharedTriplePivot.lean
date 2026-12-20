import IntervalCertificates.SharedTriple

/- All triple tests can share a single tight pair. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine

open Finset
variable {I : Type} {A : Finset I} {a b s : I → ℝ} {L U x : ℝ} {p q i : I}

/-- At a tight pair each strict interior slope is covered automatically. -/
theorem interior (f : first A a b s L x) (hp : p ∈ A) (hq : q ∈ A)
    (t : tight a b s p q x) (hi : i ∈ A) (pi : s p < s i) (iq : s i < s q) :
    hit a b s i x (a p + s p*x) := by
  exact ⟨(f.2.1 i hi q hq iq).trans t.2.ge,f.2.1 p hp i hi pi⟩

/-- A triple that can meet at any clock in the box must cover the
    intersection at the earliest clock of the full family. -/
theorem pinned (f : first A a b s L x) (hp : p ∈ A) (hq : q ∈ A)
    (t : tight a b s p q x) (hi : i ∈ A) (h : three a b s L U p q i) :
    hit a b s i x (a p + s p*x) := by
  obtain ⟨c,z,_,_,u,v,w⟩ := h
  have xc := forced t u v
  constructor
  · rw [t.2]
    rcases lt_or_ge (s i) (s q) with lt | le
    · exact f.2.1 i hi q hq lt
    exact earlier le xc w v
  rcases lt_or_ge (s p) (s i) with lt | le
  · exact f.2.1 p hp i hi lt
  exact earlier le xc u w

/-- Equal slopes at either endpoint require only the respective
    pair. This includes repeated indices and singleton intervals. -/
theorem between (f : first A a b s L x) (hp : p ∈ A) (hq : q ∈ A)
    (t : tight a b s p q x) (hi : i ∈ A) (h : pairs A a b s L U)
    (pi : s p ≤ s i) (iq : s i ≤ s q) : hit a b s i x (a p + s p*x) := by
  constructor
  · rw [t.2]
    rcases iq.eq_or_lt with eq | lt
    · obtain ⟨c,z,_,_,u,v⟩ := h i hi q hq
      have le := u.1.trans v.2
      rw [eq] at le ⊢
      exact add_le_add_right (le_of_add_le_add_right le) _
    exact f.2.1 i hi q hq lt
  rcases pi.eq_or_lt with eq | lt
  · obtain ⟨c,z,_,_,u,v⟩ := h p hp i hi
    have le := u.1.trans v.2
    rw [eq] at le ⊢
    exact add_le_add_right (le_of_add_le_add_right le) _
  exact f.2.1 p hp i hi lt

def exterior (A : Finset I) (a b s : I → ℝ) (L U : ℝ) (p q : I) : Prop :=
  ∀ i ∈ A, (s i < s p ∨ s q < s i) → three a b s L U p q i

theorem takePairs (joint : feasible A a b s L U) : pairs A a b s L U := by
  obtain ⟨c,z,lo,hi,h⟩ := joint
  exact fun i u j v => ⟨c,z,lo,hi,h i u,h j v⟩

theorem takeThree (joint : feasible A a b s L U) (hp : p ∈ A)
    (hq : q ∈ A) (hi : i ∈ A) : three a b s L U p q i := by
  obtain ⟨c,z,lo,up,h⟩ := joint
  exact ⟨c,z,lo,up,h p hp,h q hq,h i hi⟩

/-- All required triples share p and q. The same test works for
    every possible choice of a tight pair in a tie. -/
theorem pivot (f : first A a b s L x) (hp : p ∈ A) (hq : q ∈ A)
    (t : tight a b s p q x) (lu : L ≤ U) (h : pairs A a b s L U) :
    feasible A a b s L U ↔ exterior A a b s L U p q := by
  refine ⟨fun w i hi _ => takeThree w hp hq hi,fun good =>
    ⟨x,a p + s p*x,f.1,firstInRange f lu h,?_⟩⟩
  intro i hi
  rcases lt_or_ge (s i) (s p) with a' | a'
  · exact pinned f hp hq t hi (good i hi (Or.inl a'))
  rcases lt_or_ge (s q) (s i) with b' | b'
  · exact pinned f hp hq t hi (good i hi (Or.inr b'))
  exact between f hp hq t hi h a' b'

/-- The triple test uses repetitions, so it includes one and two
    rows. Keep the clock-box test even for an empty index family. -/
theorem tripleTest :
    feasible A a b s L U ↔ L ≤ U ∧
    ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, three a b s L U i j k := by
  constructor
  · intro w
    refine ⟨?_,fun _ hi _ hj _ hk => takeThree w hi hj hk⟩
    obtain ⟨_,_,l,u,_⟩ := w
    exact l.trans u
  rintro ⟨lu,g⟩
  have h : pairs A a b s L U := by
    intro i hi j hj
    obtain ⟨c,z,l,u,f,k,_⟩ := g i hi j hj j hj
    exact ⟨c,z,l,u,f,k⟩
  obtain ⟨x,f⟩ := firstExists A a b s L
  rcases f.2.2 with eq | ⟨p,hp,q,hq,t⟩
  · subst x
    obtain ⟨z,hz⟩ := atLeft f h
    exact ⟨L,z,le_rfl,lu,hz⟩
  exact (pivot f hp hq t lu h).mpr (fun _ hi _ => g p hp q hq _ hi)

/-- Failure despite pair feasibility gives three strictly ordered slopes.
    For every tight pair one can take both of its rows in the obstruction. -/
theorem obstruction (lu : L ≤ U) (h : pairs A a b s L U)
    (bad : ¬ feasible A a b s L U) :
    ∃ x, first A a b s L x ∧ L < x ∧ x ≤ U ∧
      (∀ p ∈ A, ∀ q ∈ A, tight a b s p q x →
        ∃ i ∈ A, (s i < s p ∨ s q < s i) ∧ ¬ three a b s L U p q i) := by
  obtain ⟨x,f⟩ := firstExists A a b s L
  refine ⟨x,f,?_,firstInRange f lu h,?_⟩
  · rcases f.1.eq_or_lt with eq | lt
    · subst x
      obtain ⟨z,hz⟩ := atLeft f h
      exact (bad ⟨L,z,le_rfl,lu,hz⟩).elim
    exact lt
  intro p hp q hq t
  by_contra! none
  exact bad ((pivot f hp hq t lu h).mpr (fun i hi out => none i hi out))

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine
