import IntervalCertificates.GroupSchedule
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/- Use a finite family of unordered pairs as an intermediate graph.
Enumerating the family preserves incident labels and maximum matching. -/
namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
noncomputable section

variable {n t k Q e : ℕ} {A U : Finset (Finset ℕ)} {C T : Finset ℕ}

theorem familyGraph (h : A ⊆ (range n).powersetCard 2) (mx : MaximalPairs id A U) :
    Graph n ⟨A.card,(A.biUnion id).card,U.card⟩ := by
  let E := Fintype.equivFin ↥A
  let f : ℕ → Finset ℕ := fun i => if a : i < Fintype.card ↥A then
    (E.symm ⟨i,a⟩).val else ∅
  have inj : Set.InjOn f ↑(range A.card) := by
    intro i hi j hj z
    have a : i < Fintype.card ↥A := by rw [Fintype.card_coe]; exact mem_range.mp hi
    have b : j < Fintype.card ↥A := by rw [Fintype.card_coe]; exact mem_range.mp hj
    simp only [f,dif_pos a,dif_pos b] at z
    exact congrArg Fin.val (E.symm.injective (Subtype.ext z))
  have im : (range A.card).image f = A := by
    ext a
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      have v : i < Fintype.card ↥A := by rw [Fintype.card_coe]; exact mem_range.mp hi
      simp only [f,dif_pos v]
      exact Subtype.property _
    intro m
    refine mem_image.mpr ⟨(E ⟨a,m⟩).val,mem_range.mpr ?_,?_⟩
    · rw [← Fintype.card_coe]; exact (E ⟨a,m⟩).isLt
    simp only [f,dif_pos (E ⟨a,m⟩).isLt,Fin.eta,Equiv.symm_apply_apply]
  have union (X : Finset ℕ) : (X.image f).biUnion id = X.biUnion f := by
    rw [image_biUnion]; rfl
  have all : (range A.card).biUnion f = A.biUnion id := by rw [← union,im]
  have select (i : ℕ) (hi : i ∈ range A.card) : f i ∈ A := im ▸ mem_image_of_mem f hi
  have sz (X : Finset ℕ) (sub : X ⊆ range A.card) : (X.image f).card = X.card :=
    card_image_of_injOn (fun _ a _ b z => inj (sub a) (sub b) z)
  have pack (X : Finset ℕ) (sub : X ⊆ range A.card) :
      Packed id (X.image f) ↔ Packed f X := by rw [Packed,Packed,union,sz X sub]
  let W := (range A.card).filter fun i => f i ∈ U
  have ws : W ⊆ range A.card := filter_subset _ _
  have wi : W.image f = U := by
    ext a
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp hi).2
    intro u
    obtain ⟨i,m,rfl⟩ := mem_image.mp (im.symm ▸ mx.1 u : a ∈ (range A.card).image f)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨m,u⟩,rfl⟩
  have wc : W.card = U.card := by rw [← sz W ws,wi]
  refine ⟨f,W,?_,?_,?_,congrArg card all,⟨ws,?_,?_⟩,wc⟩
  · exact fun i l => (mem_powersetCard.mp (h (select i (mem_range.mpr l)))).2
  · exact fun i l j p z => inj (mem_range.mpr l) (mem_range.mpr p) z
  · change (range A.card).biUnion f ⊆ range n
    rw [all]
    intro b hb
    obtain ⟨a,m,u⟩ := mem_biUnion.mp hb
    exact (mem_powersetCard.mp (h m)).1 u
  · rw [← pack W ws,wi]; exact mx.2.1
  · intro X sub z
    rw [wc,← sz X sub]
    exact mx.2.2 _ (by rw [← im]; exact image_subset_image sub) ((pack X sub).mpr z)

theorem cliqueCount (C : Finset ℕ) : (C.powersetCard 2).card = pairs C.card := by
  rw [card_powersetCard,Nat.choose_two_right,pairs]

theorem shortFamily (hn : t ≤ n) (h : e ≤ pairs t) :
    ∃ b, Graph n b ∧ b.m = e ∧ b.v ≤ t := by
  have z : e ≤ ((range t).powersetCard 2).card := by rw [cliqueCount,card_range];exact h
  obtain ⟨A,_,sub,eq⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) z
  obtain ⟨U,mx⟩ := maxPairs id A
  have a : A ⊆ (range n).powersetCard 2 := by
    intro i m
    obtain ⟨u,s⟩ := mem_powersetCard.mp (sub m)
    exact mem_powersetCard.mpr ⟨u.trans (range_mono hn),s⟩
  refine ⟨_,familyGraph a mx,eq,?_⟩
  have v : A.biUnion id ⊆ range t := by
    intro x m
    obtain ⟨i,m,w⟩ := mem_biUnion.mp m
    exact (mem_powersetCard.mp (sub m)).1 w
  exact (card_le_card v).trans_eq (card_range _)

end
end IntervalCertificates.Acoustic.Capacity.Construction
