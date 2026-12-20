import IntervalCertificates.GroupCountAssign
import IntervalCertificates.GroupCountLower

/- A perfect matching represented by its original edges T and a
   bijection from dummies to remaining original vertices. The dummy
   labels and the original labels are separate sorts of vertices. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section

variable {V J G : Finset ℕ} {E H T : Edges} {N s D F : ℕ} {f : ℕ → ℕ}

structure DummySizes (V J G : Finset ℕ) (N D F : ℕ) (H : Edges) : Prop where
  total : J.card = V.card - 2 * required N F H
  free : G ⊆ J
  number : G.card = min J.card (V.card - (N-F-D))

def dummyPrice (V J G : Finset ℕ) (E T : Edges) (f : ℕ → ℕ) :=
  (T \ E).card + charged J G (V \ verts E) f

theorem labelsInside (sim : Simple V H) : verts H ⊆ V := by
  intro x hx
  obtain ⟨e,a,b⟩ := mem_biUnion.mp hx
  exact (sim e a).1 b

theorem unionLabels (E T : Edges) : verts (E ∪ T) = verts E ∪ verts T := by
  ext
  simp only [verts,mem_biUnion,mem_union,or_and_right,exists_or]

theorem optionalCost (T E : Edges) : (E ∪ T).card = E.card + (T \ E).card := by
  have eq : (E ∪ T) \ E = T \ E := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  have a := card_sdiff_add_card_eq_card (show E ⊆ E ∪ T from subset_union_left)
  rw [eq] at a
  omega

theorem freeCount (sim : Simple V H) (low : E ⊆ H) (quota : N-F-D ≤ V.card)
    (sizes : DummySizes V J G N D F H) (seed : T ∈ seeds N F H) :
    J.card = (V \ verts T).card ∧
    (V \ verts (E ∪ T)).card - G.card = N-F-D - (verts (E ∪ T)).card := by
  obtain ⟨sub,pack,sz⟩ := seedIff.mp seed
  have keep : verts T ⊆ verts (E ∪ T) := labelsMono subset_union_right
  have left := (labelsMono (union_subset low sub)).trans (labelsInside sim)
  have le := card_le_card keep
  have cap := card_le_card left
  change (verts T).card = 2 * T.card at pack
  have total := sizes.total
  have free := sizes.number
  rw [card_sdiff_of_subset (keep.trans left),card_sdiff_of_subset left]
  omega

theorem priceIdentity (p : Pairing J (V \ verts T) f) (G : Finset ℕ) (E : Edges) :
    E.card + dummyPrice V J G E T f =
      (E ∪ T).card + charged J G (V \ verts (E ∪ T)) f := by
  have eq : charged J G (V \ verts E) f = charged J G (V \ verts (E ∪ T)) f := by
    unfold charged
    congr 1
    ext i
    simp only [mem_filter,unionLabels,mem_sdiff,mem_union]
    have miss (h : i ∈ J) : f i ∉ verts T := by
      have mem : f i ∈ J.image f := mem_image_of_mem f h
      rw [p.onto] at mem
      exact (mem_sdiff.mp mem).2
    exact ⟨fun h => ⟨h.1,h.2.1,fun a => a.elim h.2.2 (miss h.1.1)⟩,
      fun h => ⟨h.1,h.2.1,fun a => h.2.2 (Or.inl a)⟩⟩
  rw [dummyPrice,eq,optionalCost,add_assoc]

theorem dummyBound (sim : Simple V H) (low : E ⊆ H) (quota : N-F-D ≤ V.card)
    (sizes : DummySizes V J G N D F H) (seed : T ∈ seeds N F H)
    (p : Pairing J (V \ verts T) f) :
    quotaCost (N-F-D) (E ∪ T) ≤ E.card + dummyPrice V J G E T f := by
  have sub : V \ verts (E ∪ T) ⊆ V \ verts T :=
    sdiff_subset_sdiff (Subset.refl _) (labelsMono subset_union_right)
  have eq := (freeCount sim low quota sizes seed).2
  rw [priceIdentity p G,quotaCost,← eq]
  exact Nat.add_le_add_left (chargeBound p sizes.free sub) _

theorem dummyAttained (sim : Simple V H) (low : E ⊆ H) (quota : N-F-D ≤ V.card)
    (sizes : DummySizes V J G N D F H) (seed : T ∈ seeds N F H) :
    ∃ f, Pairing J (V \ verts T) f ∧
      quotaCost (N-F-D) (E ∪ T) = E.card + dummyPrice V J G E T f := by
  have sub : V \ verts (E ∪ T) ⊆ V \ verts T :=
    sdiff_subset_sdiff (Subset.refl _) (labelsMono subset_union_right)
  obtain ⟨eq,n⟩ := freeCount sim low quota sizes seed
  obtain ⟨f,p,b⟩ := chargeAttained eq sizes.free sub
  exact ⟨f,p,by rw [priceIdentity p G,quotaCost,b,n]⟩

/-- The minimum is attained, and every admissible pairing has at least
    this price. The outer size floor is applied separately. -/
theorem dummyMinimum (sim : Simple V H) (low : E ⊆ H) (quota : N-F-D ≤ V.card)
    (sizes : DummySizes V J G N D F H) :
    ∃ T f, T ∈ seeds N F H ∧ Pairing J (V \ verts T) f ∧
      seedCost N D F E H = E.card + dummyPrice V J G E T f ∧
      ∀ M g, M ∈ seeds N F H → Pairing J (V \ verts M) g →
        dummyPrice V J G E T f ≤ dummyPrice V J G E M g := by
  obtain ⟨T,seed,best⟩ := seedOptimal sim N D F E
  obtain ⟨f,p,eq⟩ := dummyAttained sim low quota sizes seed
  refine ⟨T,f,seed,p,best.trans eq,?_⟩
  intro M g h q
  have a := (seedBound h D E).trans (dummyBound sim low quota sizes h q)
  rw [best,eq] at a
  exact Nat.le_of_add_le_add_left a

end
end IntervalCertificates.Acoustic.Capacity.Berge
