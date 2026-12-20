import IntervalCertificates.GroupCountRange

/- The uniform problem reduces to an ordinary count window. Only when
   the first active budget is strictly above the minimum budget
   must the allowed mask be restricted to the existing labels. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H L U Z : Edges} {N F p q v w d : ℕ}

def testBudget (N F p q w : ℕ) (H : Edges) :=
  if ∀ k, ¬ Fits N w q F (profile H) k then q else firstBudget N F p H

def rangeMask (N F p q w : ℕ) (H Z : Edges) :=
  if ∀ k, ¬ Fits N w q F (profile H) k then Z
  else if p < firstBudget N F p H then inside Z (verts H) else Z

def rangeWidth (V : Finset ℕ) (N F p q w : ℕ) (E H Z : Edges) :=
  countWidth V N w (testBudget N F p q w H) F E H (rangeMask N F p q w H Z)

theorem onLabels (right : H ⊆ U) :
    U ⊆ inside Z (verts H) ↔ U ⊆ Z ∧ (verts U).card ≤ (verts H).card := by
  constructor
  · intro sub
    exact ⟨sub.trans (filter_subset _ _),card_le_card ((labelsMono sub).trans (inPart _ _))⟩
  · rintro ⟨high,bound⟩
    have eq := eq_of_subset_of_card_le (labelsMono right) bound
    intro e h
    refine mem_filter.mpr ⟨high h,?_⟩
    rw [eq]
    exact fun _ m => mem_biUnion.mpr ⟨e,h,m⟩

theorem rangeMaskBounds (high : H ⊆ Z) (N F p q w : ℕ) :
    H ⊆ rangeMask N F p q w H Z ∧ rangeMask N F p q w H Z ⊆ Z := by
  unfold rangeMask
  split
  · exact ⟨high,Subset.refl _⟩
  split
  · exact ⟨(onLabels (Subset.refl H)).mpr ⟨high,le_rfl⟩,filter_subset _ _⟩
  · exact ⟨high,Subset.refl _⟩

theorem rangeReduction (sim : Simple V Z) (pq : p ≤ q) (vw : v ≤ w) :
    (E ⊆ L ∧ L ⊆ H ∧ H ⊆ U ∧ U ⊆ Z ∧ Across N F p q v w L U) ↔
    Window N w (testBudget N F p q w H) F E H (rangeMask N F p q w H Z) L U := by
  unfold testBudget rangeMask
  by_cases empty : ∀ k, ¬ Fits N w q F (profile H) k
  · rw [if_pos empty,if_pos empty]
    constructor
    · rintro ⟨a,b,c,e,h⟩
      exact ⟨a,b,c,e,(rangeEmpty b c pq vw empty).mp h⟩
    · intro r
      exact ⟨r.low,r.left,r.right,r.high,(rangeEmpty r.left r.right pq vw empty).mpr r.same⟩
  rw [if_neg empty,if_neg empty]
  obtain ⟨i,h⟩ := not_forall.mp empty
  have hit := not_not.mp h
  have classify (r : H ⊆ U) :
      U ⊆ (if p < firstBudget N F p H then inside Z (verts H) else Z) ↔
        U ⊆ Z ∧ (p < firstBudget N F p H → (verts U).card ≤ (verts H).card) := by
    split
    next lt => rw [onLabels r]; simp only [lt,true_implies]
    next le => simp [le]
  constructor
  · rintro ⟨a,b,c,e,u⟩
    have sub : Simple V U := fun x m => sim x (e m)
    obtain ⟨same,bound⟩ := (rangeActive sub b c pq vw hit).mp u
    exact ⟨a,b,c,(classify c).mpr ⟨e,bound⟩,same⟩
  · intro r
    obtain ⟨z,b⟩ := (classify r.right).mp r.high
    have sub : Simple V U := fun x m => sim x (z m)
    exact ⟨r.low,r.left,r.right,z,(rangeActive sub r.left r.right pq vw hit).mpr ⟨r.same,b⟩⟩

theorem rangeWidthIff (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z)
    (pq : p ≤ q) (vw : v ≤ w) :
    (∃ L U, (E ⊆ L ∧ L ⊆ H ∧ H ⊆ U ∧ U ⊆ Z ∧ Across N F p q v w L U) ∧ (U \ L).card = d) ↔
      d ≤ rangeWidth V N F p q w E H Z := by
  obtain ⟨a,b⟩ := rangeMaskBounds high N F p q w
  have restricted : Simple V (rangeMask N F p q w H Z) := fun e h => sim e (b h)
  simp only [rangeReduction sim pq vw]
  exact countWidthIff restricted low a

end
end IntervalCertificates.Acoustic.Capacity.Berge
