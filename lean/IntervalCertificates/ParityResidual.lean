import IntervalCertificates.ParityTheorem

/- Removing a fixed balanced family leaves new balance conditions
only at internal vertices untouched by that family. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {A B X F : Finset E} {I : Finset V} {s t v : V}

def touched (g : Network V E) (I : Finset V) (X : Finset E) :=
  I.filter (Incident g.dst X)

def fresh (g : Network V E) (I : Finset V) (A : Finset E) := I \ touched g I A

def rank (g : Network V E) (I : Finset V) (X : Finset E) : ℕ :=
  X.card - (touched g I X).card

theorem touchBound (g : Network V E) (I : Finset V) (X : Finset E) :
    (touched g I X).card ≤ X.card := by
  have h : touched g I X ⊆ X.image g.dst := fun _ m => mem_image.mpr (mem_filter.mp m).2
  exact (card_le_card h).trans card_image_le

theorem signRank (g : Network V E) (I : Finset V) (X : Finset E) :
    (-1 : ℤ)^rank g I X = (-1 : ℤ)^degree g I X := by
  have e : degree g I X = rank g I X + 2*(touched g I X).card := by
    change X.card + (touched g I X).card = X.card - (touched g I X).card + _
    have := touchBound g I X
    omega
  rw [e,pow_add,pow_mul]
  norm_num

theorem incidentUnion (a : E → V) (X Y : Finset E) (v : V) :
    Incident a (X ∪ Y) v ↔ Incident a X v ∨ Incident a Y v := by
  simp only [Incident,mem_union]
  constructor
  · rintro ⟨e,m,z⟩
    exact m.elim (fun i => .inl ⟨e,i,z⟩) (fun i => .inr ⟨e,i,z⟩)
  rintro (⟨e,m,z⟩|⟨e,m,z⟩)
  · exact ⟨e,.inl m,z⟩
  exact ⟨e,.inr m,z⟩

theorem touchSplit (g : Network V E) (I : Finset V) (A X : Finset E) :
    (touched g I (A ∪ X)).card = (touched g I A).card +
      (touched g (fresh g I A) X).card := by
  have h : touched g I (A ∪ X) = touched g I A ∪ touched g (fresh g I A) X := by
    ext v
    simp only [fresh,touched,mem_filter,mem_union,mem_sdiff,incidentUnion]
    tauto
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_filter.mp j).1).2 i

theorem rankSplit (g : Network V E) (I : Finset V) (h : Disjoint A X) :
    rank g I (A ∪ X) = rank g I A + rank g (fresh g I A) X := by
  unfold rank
  rw [card_union_of_disjoint h,touchSplit]
  have := touchBound g I A
  have := touchBound g (fresh g I A) X
  omega

theorem residualBalance (a : Balanced g I A) :
    Balanced g I (A ∪ X) ↔ Balanced g (fresh g I A) X := by
  constructor
  · intro b v m
    obtain ⟨i,h⟩ := mem_sdiff.mp m
    have z : ¬ Incident g.dst A v := fun r => h (mem_filter.mpr ⟨i,r⟩)
    have y : ¬ Incident g.src A v := fun r => z ((a v i).mpr r)
    simpa only [incidentUnion,z,y,false_or] using b v i
  intro b v i
  rw [incidentUnion,incidentUnion,a v i]
  by_cases u : Incident g.src A v
  · simp [u]
  have m : v ∈ fresh g I A := mem_sdiff.mpr ⟨i,fun r => u ((a v i).mp (mem_filter.mp r).2)⟩
  rw [b v m]

theorem removeBalanced (a : Balanced g I A) (b : Balanced g I B) (sub : A ⊆ B) :
    Balanced g (fresh g I A) (B \ A) := by
  rw [← residualBalance a,union_sdiff_of_subset sub]
  exact b

end
end IntervalCertificates.PathParity
