import IntervalCertificates.ParityInterval

/- Transfer the interval identities to actual unions of shortest
paths. The family includes the empty union, even without a route. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {A B X F : Finset E} {I : Finset V} {s t v : V}
variable {ℓ : E → ℝ}

def closedFamily (g : Network V E) (ℓ : E → ℝ) (F : Finset E) (s t : V) :=
  insert ∅ (shortestUnions g ℓ F s t)

theorem closedSelections (h : Conditions g F I s t ℓ) :
    ∃ (H : Finset E) (p : V → ℝ), Rising g H p ∧
      closedFamily g ℓ F s t = selections g H I := by
  by_cases r : Reach g F s t
  · have pos : ∀ e ∈ F, 0 ≤ ℓ e := fun e m => (h.pos e m).le
    obtain ⟨u,k⟩ := minimumExists pos r
    obtain ⟨d,z,eq⟩ := minimumPotential pos k
    have a : Positive g F I s t ℓ d := ⟨z,h.outsideS,h.outsideT,h.start,h.stop,h.pos⟩
    have y := tightForward a
    refine ⟨_,d,y.increase,?_⟩
    rw [closedFamily,atMinimum k,← eq,familiesEq z,unionsEq y,insert_erase]
    simp [selections,Balanced,Incident]
  refine ⟨∅,fun _ => 0,by simp [Rising],?_⟩
  rw [closedFamily,noRoute ℓ r]
  ext X
  by_cases u : X = ∅
  · subst X; simp [selections,Balanced,Incident]
  simp [selections,u]

theorem rankZero (g : Network V E) (I : Finset V) : rank g I ∅ = 0 := by simp [rank]

theorem networkIntervalSum (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t) (lt : A ⊂ B) :
    (∑ X ∈ interval (closedFamily g ℓ F s t) A B,
      (-1 : ℤ)^(rank g I X - rank g I A)) = 0 := by
  obtain ⟨H,p,u,z⟩ := closedSelections h
  rw [z] at a b ⊢
  exact intervalSum u a b lt

theorem networkRankStrict (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t) (lt : A ⊂ B) :
    rank g I A < rank g I B := by
  obtain ⟨H,p,u,z⟩ := closedSelections h
  rw [z] at a b
  exact rankStrict u a b lt

theorem networkStep (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t) (lt : A ⊂ B) :
    ∃ X ∈ closedFamily g ℓ F s t, A ⊂ X ∧ X ⊆ B ∧ rank g I X = rank g I A + 1 := by
  obtain ⟨H,p,u,z⟩ := closedSelections h
  rw [z] at a b ⊢
  exact increaseOne u a b lt

def middle (L : Finset (Finset E)) (A B : Finset E) :=
  L.filter fun X => A ⊂ X ∧ X ⊂ B

theorem networkCoverIff (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t) (lt : A ⊂ B) :
    middle (closedFamily g ℓ F s t) A B = ∅ ↔ rank g I B = rank g I A + 1 := by
  constructor
  · intro z
    obtain ⟨X,x,l,u,d⟩ := networkStep h a b lt
    have n : X = B := by
      by_contra e
      have m : X ∈ middle (closedFamily g ℓ F s t) A B :=
        mem_filter.mpr ⟨x,l,u,fun w => e (Subset.antisymm u w)⟩
      rw [z] at m
      exact notMem_empty _ m
    rwa [← n]
  intro y
  apply eq_empty_of_forall_notMem
  intro X m
  obtain ⟨x,l,u⟩ := mem_filter.mp m
  have r := networkRankStrict h a x l
  have z := networkRankStrict h x b u
  omega

theorem networkAllRanks (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t)
    (sub : A ⊆ B) {i : ℕ} (lo : rank g I A ≤ i) (hi : i ≤ rank g I B) :
    ∃ X ∈ interval (closedFamily g ℓ F s t) A B, rank g I X = i := by
  induction i,lo using Nat.le_induction with
  | base => exact ⟨A,mem_filter.mpr ⟨a,Subset.rfl,sub⟩,rfl⟩
  | succ i _ ih =>
    obtain ⟨X,m,d⟩ := ih (by omega)
    obtain ⟨x,l,u⟩ := mem_filter.mp m
    have lt : X ⊂ B := by
      refine ⟨u,fun z => ?_⟩
      rw [Subset.antisymm u z] at d
      omega
    obtain ⟨Y,y,f,g',w⟩ := networkStep h x b lt
    exact ⟨Y,mem_filter.mpr ⟨y,l.trans f.1,g'⟩,by omega⟩

end
end IntervalCertificates.PathParity
