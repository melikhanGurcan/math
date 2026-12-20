import IntervalCertificates.GroupCountWindow

/- Exact local dimensions and certificates by actual graph intervals.
   The parameter s is held fixed throughout. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section

variable {V : Finset ℕ} {E H L U Z G : Edges} {N s D F d : ℕ}

def countWidth (V : Finset ℕ) (N s D F : ℕ) (E H Z : Edges) :=
  greatestSize V N s D F H Z - leastSize N s D F E H

def switches (L U : Edges) := (U \ L).powerset.image fun S => L ∪ S

theorem switchIff (sub : L ⊆ U) : G ∈ switches L U ↔ L ⊆ G ∧ G ⊆ U := by
  constructor
  · intro m
    obtain ⟨S,h,rfl⟩ := mem_image.mp m
    exact ⟨subset_union_left,union_subset sub ((mem_powerset.mp h).trans sdiff_subset)⟩
  · rintro ⟨l,u⟩
    refine mem_image.mpr ⟨G \ L,mem_powerset.mpr ?_,?_⟩
    · intro e he
      obtain ⟨a,b⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨u a,b⟩
    · ext e
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun p => l p) And.left,
        fun h => if p : e ∈ L then Or.inl p else Or.inr ⟨h,p⟩⟩

theorem switchCount (L U : Edges) : (switches L U).card = 2 ^ (U \ L).card := by
  have inj : Set.InjOn (fun S : Edges => L ∪ S) ↑(U \ L).powerset := by
    intro A ha B hb eq
    have a := mem_powerset.mp ha
    have b := mem_powerset.mp hb
    change L ∪ A = L ∪ B at eq
    ext e
    constructor
    · intro p
      have inB : e ∈ L ∪ B := eq ▸ mem_union_right L p
      exact (mem_union.mp inB).resolve_left (mem_sdiff.mp (a p)).2
    · intro p
      have inA : e ∈ L ∪ A := eq.symm ▸ mem_union_right L p
      exact (mem_union.mp inA).resolve_left (mem_sdiff.mp (b p)).2
  rw [switches,card_image_of_injOn inj,card_powerset]

theorem countWidthIff (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) :
    (∃ L U, Window N s D F E H Z L U ∧ (U \ L).card = d) ↔
      d ≤ countWidth V N s D F E H Z := by
  unfold countWidth
  constructor
  · rintro ⟨L,U,w,rfl⟩
    obtain ⟨⟨a,_⟩,⟨_,b⟩⟩ := (windowSizes sim low high).mp ⟨L,U,w,rfl,rfl⟩
    rw [card_sdiff_of_subset (w.left.trans w.right)]
    omega
  · intro le
    obtain ⟨a,b⟩ := around sim low high N s D F
    let i := max (leastSize N s D F E H) (H.card-d)
    have choices : (leastSize N s D F E H ≤ i ∧ i ≤ H.card) ∧
        (H.card ≤ i+d ∧ i+d ≤ greatestSize V N s D F H Z) := by
      unfold i
      omega
    obtain ⟨L,U,w,l,u⟩ := (windowSizes sim low high).mpr choices
    exact ⟨L,U,w,by rw [card_sdiff_of_subset (w.left.trans w.right),l,u]; omega⟩

/-- The extremal graphs, their cardinalities and all independent switches. -/
theorem widestWindow (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) (N s D F : ℕ) :
    ∃ L U, Window N s D F E H Z L U ∧
      L.card = leastSize N s D F E H ∧ U.card = greatestSize V N s D F H Z ∧
      (U \ L).card = countWidth V N s D F E H Z ∧
      (switches L U).card = 2 ^ countWidth V N s D F E H Z ∧
      (∀ G ∈ switches L U, E ⊆ G ∧ G ⊆ Z ∧ Same N s D F G H) ∧
      ∀ A B, Window N s D F E H Z A B → (B \ A).card ≤ (U \ L).card := by
  obtain ⟨a,b⟩ := around sim low high N s D F
  obtain ⟨L,U,w,l,u⟩ := (windowSizes sim low high).mpr ⟨⟨le_rfl,a⟩,⟨b,le_rfl⟩⟩
  have eq : (U \ L).card = countWidth V N s D F E H Z := by
    rw [card_sdiff_of_subset (w.left.trans w.right),l,u,countWidth]
  refine ⟨L,U,w,l,u,eq,by rw [switchCount,eq],?_,?_⟩
  · intro G m
    obtain ⟨p,q⟩ := (switchIff (w.left.trans w.right)).mp m
    exact ⟨w.low.trans p, q.trans w.high,w.interior G p q⟩
  · intro A B s
    rw [eq]
    exact (countWidthIff sim low high).mp ⟨A,B,s,rfl⟩

theorem cappedWidth (hit : Fits N s D F (profile H) s) (V : Finset ℕ) (E Z : Edges) :
    countWidth V N s D F E H Z = upperSize V N F H Z - lowerSize N s D F E H := by
  simp only [countWidth,leastSize,greatestSize,if_pos hit]

theorem rigidWidth (hit : Fits N s D F (profile H) d) (below : H.card + D < s)
    (V : Finset ℕ) (E Z : Edges) : countWidth V N s D F E H Z = 0 := by
  have miss : ¬ Fits N s D F (profile H) s := by
    intro a
    have b := (Mask.hit.mp a).2.2.1
    omega
  have ne : ¬ ∀ q, ¬ Fits N s D F (profile H) q := fun h => h d hit
  simp only [countWidth,leastSize,greatestSize,if_neg miss,if_neg ne,Nat.sub_self]

theorem emptyWidth (none : ∀ i, ¬ Fits N s D F (profile H) i)
    (V : Finset ℕ) (E Z : Edges) :
    countWidth V N s D F E H Z = emptySize N s D F H Z - E.card := by
  simp only [countWidth,leastSize,greatestSize,if_neg (none s),if_pos none]

end
end IntervalCertificates.Acoustic.Capacity.Berge
