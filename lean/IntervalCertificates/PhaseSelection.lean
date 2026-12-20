import IntervalCertificates.PhaseNearest

/- A single synchronized test just to the right of any prescribed pair
   of phases suffices for a two-unit additive bound on the robust span. -/
namespace IntervalCertificates.Acoustic.Phase
noncomputable section
open Finset

variable {I : Type} {Q : ℝ → ℤ} (p q : I → ℝ) (F : Finset (Finset I))

def Adaptive (Q : ℝ → ℤ) (p q : I → ℝ) (F : Finset (Finset I)) (r : ℝ) :=
  ∀ s t, ∃ S ∈ F, Works Q p q S s t r

def Committed (Q : ℝ → ℤ) (p q : I → ℝ) (F : Finset (Finset I)) (r : ℝ) :=
  ∃ S ∈ F, ∀ s t, Works Q p q S s t r

theorem adapt {r : ℝ} (g : Committed Q p q F r) : Adaptive Q p q F r := by
  obtain ⟨S,u,v⟩ := g
  exact fun s t => ⟨S,u,v s t⟩

variable (h : Nearest Q)
include h

theorem openRight (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ → (Q (x+u):ℝ)-(x+u) < 1/2 := by
  have a := abs_le.mp (h.err x)
  rcases a.1.eq_or_lt with e|e
  · refine ⟨1,by norm_num,fun u pos lt => ?_⟩
    have b := abs_le.mp (h.err (x+u))
    have y : Q (x+u) < Q x + 2 := by
      exact_mod_cast (show (Q (x+u):ℝ) < (Q x:ℝ)+2 by linarith)
    have z : (Q (x+u):ℝ) ≤ (Q x:ℝ) + 1 := by
      exact_mod_cast (show Q (x+u) ≤ Q x+1 by omega)
    linarith
  · refine ⟨(Q x:ℝ)-x+1/2,by linarith,fun u pos lt => ?_⟩
    have b := abs_le.mp (h.err (x+u))
    have y : Q (x+u) < Q x + 1 := by
      exact_mod_cast (show (Q (x+u):ℝ) < (Q x:ℝ)+1 by linarith)
    have z : (Q (x+u):ℝ) ≤ (Q x:ℝ) := by
      exact_mod_cast (show Q (x+u) ≤ Q x by omega)
    linarith

theorem simultaneous (S : Finset I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ →
      ∀ i ∈ S, (Q (p i+u):ℝ)-(p i+u) < 1/2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha,fa⟩ := ih
    obtain ⟨b,hb,fb⟩ := openRight h (p i)
    refine ⟨min a b,lt_min ha hb,fun u hu lu j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|e
    · exact fb u hu (lt_min_iff.mp lu).2
    · exact fa u hu (lt_min_iff.mp lu).1 j e

theorem shortfall (x y : ℝ) (strict : (Q x:ℝ)-x < 1/2) :
    (Q (1/2+(y-x)):ℝ) ≤ (Q y:ℝ) - Q x + 1 := by
  have a := abs_le.mp (h.err y)
  have b := abs_le.mp (h.err (1/2+(y-x)))
  have l : Q (1/2+(y-x)) < Q y - Q x + 2 := by
    exact_mod_cast (show (Q (1/2+(y-x)):ℝ) < (Q y:ℝ) - Q x + 2 by linarith)
  exact_mod_cast (show Q (1/2+(y-x)) ≤ Q y - Q x + 1 by omega)

theorem selectAt (S : Finset I) (s t r : ℝ)
    (a : ∀ i ∈ S, (Q (p i+s):ℝ)-(p i+s) < 1/2)
    (b : ∀ i ∈ S, (Q (q i+t):ℝ)-(q i+t) < 1/2)
    (g : Works Q p q S s t r) : ∀ x y, Works Q p q S x y (r+1/2) := by
  apply (robust p q h ..).mpr
  intro i hi j hj
  have first := shortfall h (p i+s) (p j+s) (a i hi)
  have last := shortfall h (q j+t) (q i+t) (b j hj)
  rw [show p j+s-(p i+s) = p j-p i by ring] at first
  rw [show q i+t-(q j+t) = q i-q j by ring] at last
  have g' := (worksIff ..).mp g i hi j hj
  unfold lag at g'
  unfold cost
  linarith

theorem neighborhood (s t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ →
      ∀ S ∈ F, ∀ r, Works Q p q S (s+u) (t+u) r →
      ∀ x y, Works Q p q S x y (r+1/2) := by
  classical
  let U := F.biUnion id
  obtain ⟨a,ha,fa⟩ := simultaneous (fun i => p i+s) h U
  obtain ⟨b,hb,fb⟩ := simultaneous (fun i => q i+t) h U
  refine ⟨min a b,lt_min ha hb,fun u hu lu S e r => selectAt p q h S _ _ r ?_ ?_⟩
  · intro i hi
    simpa only [add_assoc] using fa u hu (lt_min_iff.mp lu).1 i
      (mem_biUnion.mpr ⟨S,e,hi⟩)
  · intro i hi
    simpa only [add_assoc] using fb u hu (lt_min_iff.mp lu).2 i
      (mem_biUnion.mpr ⟨S,e,hi⟩)

theorem commit (r : ℝ) (g : Adaptive Q p q F r) : Committed Q p q F (r+1/2) := by
  obtain ⟨δ,d,e⟩ := neighborhood p q F h 0 0
  obtain ⟨S,u,f⟩ := g (0+δ/2) (0+δ/2)
  exact ⟨S,u,e (δ/2) (by linarith) (by linarith) S u r f⟩

end
end IntervalCertificates.Acoustic.Phase
