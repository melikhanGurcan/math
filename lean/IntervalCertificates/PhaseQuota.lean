import IntervalCertificates.PhaseObstruction

namespace IntervalCertificates.Acoustic.Phase
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℝ → ℤ}

def anchored (p : I → ℝ) : Option I → ℝ
  | none => 0
  | some i => p i

def family (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset (Option I)) :=
  univ.powerset.filter fun S => none ∈ S ∧ 2 ≤ S.card

theorem inFamily (i : I) : ({none,some i} : Finset (Option I)) ∈ family I := by
  simp [family]

theorem alternative {S : Finset (Option I)} (e : S ∈ family I) :
    none ∈ S ∧ ∃ i, some i ∈ S := by
  obtain ⟨_,n,t⟩ := mem_filter.mp e
  refine ⟨n,?_⟩
  by_contra! bad
  have u : S ⊆ {none} := by
    rintro (_|i) hi
    · simp
    · exact (bad i hi).elim
  have l := card_le_card u
  rw [card_singleton] at l
  omega

variable (p q : I → ℝ)

omit [Fintype I] in
theorem options {r s t : ℝ} (i : I) (h : 0 ≤ r) :
    Works Q (anchored p) (anchored q) {none,some i} s t r ↔
    (inc Q s (p i):ℝ) - inc Q t (q i) ≤ 4*r ∧
    (inc Q t (q i):ℝ) - inc Q s (p i) ≤ 4*r := by
  rw [worksIff]
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,lag,anchored,zero_add,
    inc,Int.cast_sub]
  constructor
  · intro a
    constructor <;> linarith
  · intro a
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

omit [Fintype I] in
theorem restrictPair {r s t : ℝ} {i : I} {S : Finset (Option I)}
    (f : Works Q (anchored p) (anchored q) S s t r)
    (a : none ∈ S) (b : some i ∈ S) :
    Works Q (anchored p) (anchored q) {none,some i} s t r := by
  obtain ⟨d,g⟩ := f
  refine ⟨d,fun j hj => g j ?_⟩
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl <;> assumption

theorem adaptiveZero :
    Adaptive Q (anchored p) (anchored q) (family I) 0 ↔
      ∀ s t, ∃ i, inc Q s (p i) = inc Q t (q i) := by
  constructor
  · intro g s t
    obtain ⟨S,e,f⟩ := g s t
    obtain ⟨a,i,b⟩ := alternative e
    have u := (options p q i le_rfl).mp (restrictPair p q f a b)
    exact ⟨i,by exact_mod_cast (show (inc Q s (p i):ℝ) = inc Q t (q i) by linarith)⟩
  · intro g s t
    obtain ⟨i,e⟩ := g s t
    exact ⟨_,inFamily i,(options p q i le_rfl).mpr (by simp [e])⟩

theorem fixedLower (h : Nearest Q) (hard : ∀ i, Hard Q (p i) (q i)) {r : ℝ}
    (f : Committed Q (anchored p) (anchored q) (family I) r) : 1/2 ≤ r := by
  obtain ⟨S,e,g⟩ := f
  obtain ⟨a,i,b⟩ := alternative e
  obtain ⟨s,t,z⟩ := hardWitness h _ _ (hard i)
  have u := (options p q i (positive _ _ ⟨_,a⟩ (g s t))).mp (restrictPair p q (g s t) a b)
  rcases z with z|z
  · have : (2:ℝ) ≤ inc Q s (p i) - (inc Q t (q i):ℝ) := by exact_mod_cast z
    linarith
  · have : (2:ℝ) ≤ inc Q t (q i) - (inc Q s (p i):ℝ) := by exact_mod_cast z
    linarith

theorem fiveSharp (h : Nearest Q) :
    Level (Adaptive Q (anchored leftFive) (anchored rightFive) (family (Fin 4))) 0 ∧
    Level (Committed Q (anchored leftFive) (anchored rightFive) (family (Fin 4))) 2 := by
  have z := (adaptiveZero leftFive rightFive).mpr (fiveSelection h)
  have y := commit _ _ _ h _ z
  constructor
  · intro r
    constructor
    · intro g
      obtain ⟨S,e,f⟩ := g 0 0
      have := positive _ _ ⟨_,(alternative e).1⟩ f
      push_cast
      linarith
    · intro l s t
      obtain ⟨S,e,f⟩ := z s t
      push_cast at l
      exact ⟨S,e,climb _ _ f (by linarith)⟩
  · intro r
    constructor
    · intro g
      have := fixedLower _ _ h (fiveHard h) g
      push_cast
      linarith
    · intro l
      obtain ⟨S,e,f⟩ := y
      push_cast at l
      exact ⟨S,e,fun s t => climb _ _ (f s t) (by linarith)⟩

end
end IntervalCertificates.Acoustic.Phase
