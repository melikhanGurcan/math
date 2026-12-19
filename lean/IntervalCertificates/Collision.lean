import IntervalCertificates.SharpCells

/-! Support equivalence and inactive slope coordinates. All statements keep
the row labels fixed, including the two shared labels of each adjacency. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ} {s t : Fin m → ℝ}

def SameMinimalSupports (s t : Fin m → ℝ) : Prop :=
  ∀ S, (∃ u, IrredAt s u ∧ rows u = S) ↔ (∃ v, IrredAt t v ∧ rows v = S)

private theorem transferMinimal (h : SameSupports s t) (S : Finset (Row m))
    (u : Weights m) (hu : IrredAt s u) (e : rows u = S) :
    ∃ v, IrredAt t v ∧ rows v = S := by
  subst S
  obtain ⟨v,hv,k⟩ := (h _).mp ⟨u,hu.1,rfl⟩
  refine ⟨v,⟨hv,?_⟩,k⟩
  intro w hw sub
  obtain ⟨z,hz,f⟩ := (h _).mpr ⟨w,hw,rfl⟩
  rw [k] at sub ⊢
  rw [← f] at sub ⊢
  exact hu.2 z hz sub

private theorem transferFamily (h : SameMinimalSupports s t) (S : Finset (Row m))
    (u : Weights m) (hu : NormalAt s u) (e : rows u = S) :
    ∃ v, NormalAt t v ∧ rows v = S := by
  subst S
  refine (supportDecompositionAt t _).mpr ⟨normalRowsNonemptyAt hu,?_⟩
  intro i hi
  obtain ⟨w,hw,mem,sub⟩ := irreducibleContainingAt hu hi
  obtain ⟨v,hv,k⟩ := (h _).mp ⟨w,hw,rfl⟩
  exact ⟨v,hv,by rw [k]; exact mem,by rw [k]; exact sub⟩

/-- Equality of all supports is equivalent to equality on the
    inclusion-minimal subfamilies, with no hypothesis on the slopes. -/
theorem minimalSupportsIff : SameMinimalSupports s t ↔ SameSupports s t := by
  constructor
  · intro h S
    constructor
    · rintro ⟨u,hu,e⟩
      exact transferFamily h S u hu e
    · rintro ⟨u,hu,e⟩
      exact transferFamily (fun T => (h T).symm) S u hu e
  · intro h S
    constructor
    · rintro ⟨u,hu,e⟩
      exact transferMinimal h S u hu e
    · rintro ⟨u,hu,e⟩
      exact transferMinimal (fun T => (h T).symm) S u hu e

theorem minimalEnvironments {i : Fin m} {x y : ℝ} :
    (∀ a : Fin m → ℝ, SameMinimalSupports (fun j => if j = i then x else a j)
      (fun j => if j = i then y else a j)) ↔ SameCell (i.val+1 < m) x y := by
  exact (forall_congr' fun _ => minimalSupportsIff).trans allEnvironments

/-- For equality of weights, the slopes matter precisely where at least
    one normalized certificate can assign positive mass to the extra row. -/
theorem normalInclusionIff :
    (∀ u, NormalAt s u → NormalAt t u) ↔
      ∀ i, s i ≠ t i → ∀ u, NormalAt s u → u (E i) = 0 := by
  constructor
  · intro h i ne u hu
    have hz : (s i - t i) * u (E i) = 0 := by
      linarith only [(hu.2.1 i).2,((h u hu).2.1 i).2]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ne)
  · intro h u hu
    refine ⟨hu.1,fun i => ⟨(hu.2.1 i).1,?_⟩,hu.2.2⟩
    by_cases eq : s i = t i
    · rw [← eq]
      exact (hu.2.1 i).2
    · have z := (hu.2.1 i).2
      rw [h i eq u hu] at z ⊢
      simpa only [mul_zero] using z

/-- Across two consecutive links, a nonpositive first slope followed by
    a slope at most -1 forces both slope-dependent products to vanish. -/
theorem adjacentZeros {i j : Fin m} (adj : i.succ = j.castSucc)
    (hi : s i ≤ 0) (hj : s j ≤ -1) {u : Weights m} (hu : NormalAt s u) :
    u (B i.castSucc) = 0 ∧ u (A j.succ) = 0 ∧
    s i * u (E i) = 0 ∧ (1 + s j) * u (E j) = 0 := by
  have h := (hu.2.1 i).2
  rw [adj] at h
  have left := mul_nonpos_of_nonpos_of_nonneg hi (hu.1 (E i))
  have right := mul_nonpos_of_nonpos_of_nonneg (show 1 + s j ≤ 0 by linarith) (hu.1 (E j))
  have z : 2*u (B i.castSucc) + 2*u (A j.succ) =
      s i * u (E i) + (1+s j) * u (E j) := by
    linarith only [h,(hu.2.1 j).1,(hu.2.1 j).2]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [z,left,right,hu.1 (B i.castSucc),hu.1 (A j.succ)]

/-- An inactive coordinate can be certified from either adjacent pair.
    Different coordinates may use different neighbors in the two chains. -/
def blocked (s : Fin m → ℝ) (i : Fin m) : Prop :=
  (s i < 0 ∧ ∃ j : Fin m, i.succ = j.castSucc ∧ s j ≤ -1) ∨
  (s i < -1 ∧ ∃ j : Fin m, j.succ = i.castSucc ∧ s j ≤ 0)

theorem blockedZero {i : Fin m} (h : blocked s i) {u : Weights m} (hu : NormalAt s u) :
    u (E i) = 0 := by
  rcases h with ⟨hi,j,adj,hj⟩ | ⟨hi,j,adj,hj⟩
  · exact (mul_eq_zero.mp (adjacentZeros adj hi.le hj hu).2.2.1).resolve_left hi.ne
  · exact (mul_eq_zero.mp (adjacentZeros adj hj hi.le hu).2.2.2).resolve_left
      (show 1 + s i ≠ 0 by linarith)

theorem blockedCollision (h : ∀ i, s i ≠ t i → blocked s i ∧ blocked t i) :
    (∀ u, NormalAt s u ↔ NormalAt t u) ∧ SameSupports s t := by
  have k : ∀ u, NormalAt s u ↔ NormalAt t u := fun u =>
    ⟨normalInclusionIff.mpr (fun i ne _ hu => blockedZero (h i ne).1 hu) u,
      normalInclusionIff.mpr (fun i ne _ hu => blockedZero (h i ne.symm).2 hu) u⟩
  exact ⟨k,fun S => exists_congr fun u => and_congr_left' (k u)⟩

/-- A fixed nonempty collision family. The index order is A, B, E. -/
def twoBlockVector : Weights 2 :=
  Sum.elim ![1/3,1/6,0] (Sum.elim ![0,1/6,1/3] ![0,0])

theorem twoBlockWitness (s : Fin 2 → ℝ) : NormalAt s twoBlockVector := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i|i) <;> fin_cases i <;> norm_num [twoBlockVector,Sum.elim]
  · intro i
    fin_cases i <;> constructor <;> norm_num [twoBlockVector,A,B,E,Sum.elim,
      show (![1/3,1/6,0] : Fin 3 → ℝ) 2 = 0 from rfl,
      show (![0,1/6,1/3] : Fin 3 → ℝ) 2 = 1/3 from rfl]
  · norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, twoBlockVector, Sum.elim]

/-- The entire feasible set reduces to the displayed singleton for these
    slopes, including the nonterminal cut at -1 and both sides of it. -/
theorem twoBlockUnique {s : Fin 2 → ℝ} (h₀ : s 0 < 0) (h₁ : s 1 < -1)
    (u : Weights 2) : NormalAt s u ↔ u = twoBlockVector := by
  refine ⟨fun hu => ?_,fun h => h.symm ▸ twoBlockWitness s⟩
  obtain ⟨b,a,l,r⟩ := adjacentZeros (i:=0) (j:=1) rfl h₀.le h₁.le hu
  have e₀ := (mul_eq_zero.mp l).resolve_left h₀.ne
  have e₁ := (mul_eq_zero.mp r).resolve_left (show 1 + s 1 ≠ 0 by linarith)
  change u (B 0) = 0 at b
  change u (A 2) = 0 at a
  have t : u (A 0) + (u (A 1) + (u (A 2) + 0)) +
      (u (B 0) + (u (B 1) + (u (B 2) + 0)) + (u (E 0) + (u (E 1) + 0))) = 1 := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, A, B, E] using hu.2.2
  have f : u (A 0) + u (B 0) - u (A 1) - u (B 1) + u (E 0) = 0 := (hu.2.1 0).1
  have g : 2*u (B 0) + u (A 1) - u (B 1) - s 0 * u (E 0) = 0 := (hu.2.1 0).2
  have k : u (A 1) + u (B 1) - u (A 2) - u (B 2) + u (E 1) = 0 := (hu.2.1 1).1
  rw [e₀] at g
  funext i
  rcases i with i|i|i <;> fin_cases i <;> norm_num [twoBlockVector,Sum.elim] <;>
    simp only [A,B,E] at a b e₀ e₁ t f g k <;> linarith! only [a,b,e₀,e₁,t,f,g,k]

end
end IntervalCertificates.Pentagons
