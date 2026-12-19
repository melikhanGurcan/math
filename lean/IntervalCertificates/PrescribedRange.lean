import IntervalCertificates.PrescribedZero

/- A complete classification allowing zero as a prescribed value. -/
namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton
noncomputable section
variable {m n : ℕ} {t : Fin m → ℝ} {P : ℕ → Prop}

def Initial (j : ℕ) : ℕ → Prop := fun i => i ≤ j

def Shape (P : ℕ → Prop) : Prop :=
  (∃ k, Bounded P k) ∨ ∃ j, j ≤ 2 ∧ P = Initial j

theorem classifyRange (h : counts (NormalAt t) = P ∨ counts (IrredAt t) = P) :
    Shape P := by
  classical
  have up : ∀ i, P i → counts (NormalAt t) i := by
    intro i e
    rcases h with h|h
    · exact h.symm ▸ e
    rw [← h] at e
    obtain ⟨u,f,k⟩ := e
    exact ⟨u,f.1,k⟩
  have down : ∀ i, counts (IrredAt t) i → P i := by
    rintro i ⟨u,f,k⟩
    rcases h with h|h
    · rw [← h]
      exact ⟨u,f.1,k⟩
    rw [← h]
    exact ⟨u,f,k⟩
  have b : ∀ i, P i → i ≤ m := fun i e => countBound (up i e)
  by_cases z : P 0
  · have l := zeroIff.mp (up 0 z)
    have s : ∀ i, P i → i ≤ 2 := fun i e => (b _ e).trans l
    right
    by_cases a : P 2
    · have eq := le_antisymm l (b 2 a)
      subst m
      have p := down 1 (oneMinimal (twoGivesOne (up 2 a)))
      refine ⟨2,le_rfl,funext fun i => propext ⟨s i,?_⟩⟩
      intro e
      unfold Initial at e
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> assumption
    by_cases p : P 1
    · refine ⟨1,by decide,funext fun i => propext ⟨?_,?_⟩⟩
      · intro y
        have := s _ y
        have : i ≠ 2 := fun e => a (e ▸ y)
        unfold Initial
        omega
      intro e
      unfold Initial at e
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
    refine ⟨0,by decide,funext fun i => propext ⟨?_,?_⟩⟩
    · intro y
      have := s _ y
      have ne : i ≠ 2 := fun e => a (e ▸ y)
      have np : i ≠ 1 := fun e => p (e ▸ y)
      unfold Initial
      omega
    intro e
    unfold Initial at e
    exact (show i = 0 by omega).symm ▸ z
  exact Or.inl ⟨m,fun i e => ⟨by
    have : i ≠ 0 := fun y => z (y ▸ e)
    omega,b _ e⟩⟩

theorem sandwich {k : ℕ} (lo : ∀ i, i ≤ k → counts (IrredAt t) i)
    (hi : ∀ i, counts (NormalAt t) i → i ≤ k) : Realizes t (Initial k) := by
  have sub : ∀ i, counts (IrredAt t) i → counts (NormalAt t) i :=
    fun _ ⟨u,e,h⟩ => ⟨u,e.1,h⟩
  exact ⟨funext fun i => propext ⟨hi i,fun p => sub i (lo i p)⟩,
    funext fun i => propext ⟨fun p => hi i (sub i p),lo i⟩⟩

theorem zeros : ∀ (i j k : Fin 6) (b c : Bool),
    stepB 0 i b j = true → stepB 0 j c k = true → b = false ∧ c = false := by
  decide +kernel

theorem initialZero : Realizes (slope ∘ (fun _ : Fin 2 => 0)) (Initial 0) := by
  apply sandwich
  · intro i e
    rw [show i = 0 by omega]
    exact (shortZero _ (by decide)).2
  · intro i e
    rw [routes,realized] at e
    obtain ⟨a,r⟩ := e
    obtain ⟨j,b,k,h,t,rfl⟩ := (openRoute ..).mp r
    obtain ⟨q,c,u,f,l,rfl⟩ := (openRoute ..).mp t
    obtain ⟨rfl,rfl⟩ := zeros _ _ _ _ _ h f
    rw [((zeroRoute ..).mp l).2]
    decide

theorem initialOne : Realizes (slope ∘ (fun _ : Fin 1 => 2)) (Initial 1) := by
  refine sandwich ?_ (fun _ e => countBound e)
  intro i e
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact (shortZero _ (by decide)).2
  apply oneMinimal
  rw [routes,realized]
  exact ⟨0,(openRoute ..).mpr ⟨4,true,0,twoReach 0,(zeroRoute ..).mpr ⟨by decide,rfl⟩,rfl⟩⟩

theorem initialTwo : Realizes (slope ∘ (put 2 (put 2 (Fin.elim0 : Word 0)))) (Initial 2) := by
  refine sandwich ?_ (fun _ e => countBound e)
  intro i e
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (shortZero _ (by decide)).2
  · apply oneMinimal
    rw [routes,realized]
    exact ⟨0,idle 2 ((first ..).mpr ⟨4,true,0,twoReach 0,(zeroRoute ..).mpr ⟨by decide,rfl⟩,rfl⟩)⟩
  apply extract
  rw [realized]
  let Q : ℕ → Prop := fun j => 0 < j
  exact (select (select (narrow (base (P := Q) (by decide))) (by decide)) (by decide)).start
    2 (by decide) le_rfl

/-- Across positive chain lengths, each possible spectrum is realized
    by a single input matching it on both kinds of supports. -/
theorem allShapes (P : ℕ → Prop) :
    (∃ m, 1 ≤ m ∧ ∃ t : Fin m → ℝ, Realizes t P) ↔ Shape P := by
  constructor
  · rintro ⟨m,_,t,h⟩
    exact classifyRange (Or.inl h.1)
  · rintro (⟨k,h⟩|⟨j,b,rfl⟩)
    · have y : Bounded P (k+1) := fun i e => ⟨(h i e).1,Nat.le_succ_of_le (h i e).2⟩
      refine ⟨2*(k+1)+(k+1)%2,by omega,?_⟩
      exact (universalIff _ _ (by omega : 1 ≤ k+1)).mpr le_rfl P y
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · exact ⟨2,by decide,_,initialZero⟩
      · exact ⟨1,by decide,_,initialOne⟩
      · exact ⟨2,by decide,_,initialTwo⟩

end
end IntervalCertificates.Pentagons.Projection.Prescribed
