import IntervalCertificates.GroupCountLower

/- Localizing an improvement in overlap to a single connected component.
   The component is obtained by minimizing a separated edge subfamily. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {B S A T M E : Edges}

def Piece (B S : Edges) := S ⊆ B ∧ Disjoint (verts S) (verts (B \ S))

def Linked (S : Edges) := ∀ A ⊆ S, A.Nonempty → A ≠ S →
  ∃ e ∈ S \ A, ∃ x ∈ e, x ∈ verts A

def gain (E T M S : Edges) := ((T ∩ S) ∩ E).card < ((M ∩ S) ∩ E).card

theorem splitPiece (b : Piece B S) (p : Piece S A) :
    Piece B A ∧ Piece B (S \ A) := by
  constructor
  · refine ⟨p.1.trans b.1,disjoint_left.mpr ?_⟩
    intro x a h
    obtain ⟨e,he,u⟩ := mem_biUnion.mp h
    obtain ⟨m,n⟩ := mem_sdiff.mp he
    by_cases q : e ∈ S
    · exact disjoint_left.mp p.2 a (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨q,n⟩,u⟩)
    exact disjoint_left.mp b.2 (labelsMono p.1 a) (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨m,q⟩,u⟩)
  · refine ⟨sdiff_subset.trans b.1,disjoint_left.mpr ?_⟩
    intro x a h
    obtain ⟨e,he,u⟩ := mem_biUnion.mp h
    obtain ⟨m,n⟩ := mem_sdiff.mp he
    by_cases q : e ∈ S
    · have k : e ∈ A := Classical.byContradiction fun out => n (mem_sdiff.mpr ⟨q,out⟩)
      exact disjoint_left.mp p.2 (mem_biUnion.mpr ⟨e,k,u⟩) a
    exact disjoint_left.mp b.2 (labelsMono sdiff_subset a)
      (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨m,q⟩,u⟩)

theorem splitOverlap (sub : A ⊆ S) (T E : Edges) :
    ((T ∩ (S \ A)) ∩ E).card + ((T ∩ A) ∩ E).card = ((T ∩ S) ∩ E).card := by
  have inc : (T ∩ A) ∩ E ⊆ (T ∩ S) ∩ E :=
    inter_subset_inter (inter_subset_inter (Subset.refl _) sub) (Subset.refl _)
  have eq : ((T ∩ S) ∩ E) \ ((T ∩ A) ∩ E) = (T ∩ (S \ A)) ∩ E := by
    ext
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [← eq,card_sdiff_add_card_eq_card inc]

theorem improvingPiece (better : (T ∩ E).card < (M ∩ E).card) :
    ∃ S, Piece (T ∪ M) S ∧ gain E T M S ∧ Linked S := by
  let B := T ∪ M
  let good := B.powerset.filter fun S => Piece B S ∧ gain E T M S
  have whole : B ∈ good := by
    have t : T ∩ B = T := inter_eq_left.mpr subset_union_left
    have m : M ∩ B = M := inter_eq_left.mpr subset_union_right
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),⟨Subset.refl _,?_⟩,?_⟩
    · simp [verts]
    · rwa [gain,t,m]
  obtain ⟨S,s,best⟩ := exists_min_image good card ⟨B,whole⟩
  obtain ⟨_,piece,h⟩ := mem_filter.mp s
  refine ⟨S,piece,h,?_⟩
  intro A sub ne diff
  by_contra none
  have split : Piece S A := by
    refine ⟨sub,disjoint_left.mpr ?_⟩
    intro x hx y
    obtain ⟨e,a,u⟩ := mem_biUnion.mp y
    exact none ⟨e,a,x,u,hx⟩
  have no (P : Edges) (p : Piece B P) (small : P.card < S.card) : ¬ gain E T M P :=
    fun g => (not_le_of_gt small) (best P (mem_filter.mpr ⟨mem_powerset.mpr p.1,p,g⟩))
  have a := no A (splitPiece piece split).1
    (card_lt_card ⟨sub,fun u => diff (Subset.antisymm sub u)⟩)
  have rem := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr ne
  have b := no (S \ A) (splitPiece piece split).2 (by omega)
  have ct := splitOverlap sub T E
  have cm := splitOverlap sub M E
  unfold gain at h a b
  omega

/-- A connected nonempty family of two-element edges has at most one
    more vertex than edges. The empty case is harmless. -/
theorem linkedBound (sim : Simple V S) (linked : Linked S) : (verts S).card ≤ S.card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨e,he⟩
  · simp [verts]
  let good := S.powerset.filter fun A => A.Nonempty ∧ (verts A).card ≤ A.card + 1
  have start : ({e} : Edges) ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),singleton_nonempty _,?_⟩
    simp [verts,(sim e he).2]
  obtain ⟨A,h,best⟩ := exists_max_image good card ⟨_,start⟩
  obtain ⟨a,ne,size⟩ := mem_filter.mp h
  have sub := mem_powerset.mp a
  by_cases eq : A = S
  · exact eq ▸ size
  obtain ⟨u,m,x,p,q⟩ := linked A sub ne eq
  obtain ⟨uS,out⟩ := mem_sdiff.mp m
  have v : verts (insert u A) = u ∪ verts A := by simp [verts]
  have pos : 0 < (u ∩ verts A).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨p,q⟩⟩
  have sum := card_union_add_card_inter u (verts A)
  have two := (sim _ uS).2
  have b : insert u A ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset uS sub),insert_nonempty _ _,?_⟩
    rw [v,card_insert_of_notMem out]
    omega
  have d := best _ b
  rw [card_insert_of_notMem out] at d
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
