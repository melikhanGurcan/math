import IntervalCertificates.GroupCountLex

/- One additive price on original edges encodes the lexicographic
   objective. Every optimizer is valid for all label quotas with
   fixed N and F. Dummy edges may be assigned zero price. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section

variable {V : Finset ℕ} {H T M E : Edges} {N s D F : ℕ}

def edgePrice (V : Finset ℕ) (E : Edges) (e : Finset ℕ) :=
  (if e ∉ E then V.card + 1 else 0) + (e ∩ verts E).card

def totalPrice (V : Finset ℕ) (E T : Edges) := ∑ e ∈ T, edgePrice V E e

theorem packedDistinct (sim : Simple V T) (p : Packed id T) :
    (↑T : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro e he f hf ne
  change Disjoint e f
  have sub : ({e,f} : Edges) ⊆ T := insert_subset he (singleton_subset_iff.mpr hf)
  have le := packedLower sim p sub
  rw [card_insert_of_notMem (by simpa using ne : e ∉ ({f} : Edges)),card_singleton] at le
  have v : verts ({e,f} : Edges) = e ∪ f := by simp [verts]
  rw [v] at le
  have b := card_union_add_card_inter e f
  rw [(sim e he).2,(sim f hf).2] at b
  exact disjoint_left.mpr fun _ h k => by
    have q : 0 < (e ∩ f).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨h,k⟩⟩
    omega

theorem priceEq (sim : Simple V T) (p : Packed id T) (E : Edges) :
    totalPrice V E T = (V.card+1) * (T \ E).card + (verts T ∩ verts E).card := by
  have optional : T.filter (fun e => e ∉ E) = T \ E := by
    ext
    simp
  have eq : (∑ e ∈ T, if e ∉ E then V.card+1 else 0) = (V.card+1) * (T \ E).card := by
    rw [← sum_filter (fun e => e ∉ E) (fun _ => V.card+1),optional]
    simp [Nat.mul_comm]
  have disj : (↑T : Set (Finset ℕ)).PairwiseDisjoint (fun e => e ∩ verts E) := by
    intro e he f hf ne
    exact (packedDistinct sim p he hf ne).mono inter_subset_left inter_subset_left
  have union : T.biUnion (fun e => e ∩ verts E) = verts T ∩ verts E := by
    ext x
    simp only [mem_biUnion,mem_inter,verts,id_eq,← and_assoc,exists_and_right]
  unfold totalPrice edgePrice
  rw [sum_add_distrib,eq,← card_biUnion disj,union]

theorem priceOrder (sim : Simple V H) (t : T ∈ seeds N F H) (m : M ∈ seeds N F H)
    (le : totalPrice V E T ≤ totalPrice V E M) :
    (M ∩ E).card ≤ (T ∩ E).card ∧
    ((M ∩ E).card = (T ∩ E).card → (verts (E ∪ M)).card ≤ (verts (E ∪ T)).card) := by
  obtain ⟨sub,p,c⟩ := seedIff.mp t
  obtain ⟨inc,q,d⟩ := seedIff.mp m
  have st : Simple V T := fun e h => sim e (sub h)
  have sm : Simple V M := fun e h => sim e (inc h)
  rw [priceEq st p,priceEq sm q] at le
  have a := card_sdiff_add_card_inter T E
  have b := card_sdiff_add_card_inter M E
  constructor
  · by_contra! wrong
    have extra : (M \ E).card + 1 ≤ (T \ E).card := by omega
    have gap := Nat.mul_le_mul_left (V.card+1) extra
    rw [Nat.mul_add,Nat.mul_one] at gap
    have bounded := card_le_card ((show verts M ∩ verts E ⊆ verts M from
      inter_subset_left).trans (labelsInside sm))
    omega
  · intro eq
    have equal : (T \ E).card = (M \ E).card := by omega
    rw [equal] at le
    have u := card_union_add_card_inter (verts T) (verts E)
    have v := card_union_add_card_inter (verts M) (verts E)
    change (verts M).card = 2 * M.card at q
    change (verts T).card = 2 * T.card at p
    rw [unionLabels,unionLabels,union_comm (verts E) (verts M),union_comm (verts E) (verts T)]
    omega

theorem pricePreferred (sim : Simple V H) (seed : T ∈ seeds N F H)
    (best : ∀ M ∈ seeds N F H, totalPrice V E T ≤ totalPrice V E M) :
    Preferred N F E H T :=
  ⟨seed,fun _ h => priceOrder sim seed h (best _ h)⟩

/-- A single fixed-cardinality price optimum works simultaneously for
    every D, and constructs lower endpoints for every applicable s. -/
theorem simultaneousPrice (sim : Simple V H) (low : E ⊆ H) (N F : ℕ) :
    ∃ T ∈ seeds N F H, (∀ M ∈ seeds N F H, totalPrice V E T ≤ totalPrice V E M) ∧
      (∀ D, seedCost N D F E H = quotaCost (N-F-D) (E ∪ T)) ∧
      ∀ s D, Fits N s D F (profile H) s →
        ∃ L, E ∪ T ⊆ L ∧ L ⊆ H ∧ L.card = lowerSize N s D F E H ∧ Same N s D F L H := by
  obtain ⟨T,t,best⟩ := exists_min_image _ (totalPrice V E) (seedsNonempty sim N F)
  have eq := preferredOptimal sim (pricePreferred sim t best)
  refine ⟨T,t,best,eq,?_⟩
  intro s D hit
  have upper := lowerSizeBound sim low (Subset.refl _) hit (fun _ => Iff.rfl)
  exact lowerWithSeed sim low hit t (eq D) le_rfl upper

end
end IntervalCertificates.Acoustic.Capacity.Berge
