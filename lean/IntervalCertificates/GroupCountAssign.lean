import IntervalCertificates.GroupCountQuota

/- Finite assignment of dummy labels to uncovered original labels.
   The free dummies can be assigned to any equally large subset. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset
noncomputable section

variable {J G W X Y : Finset ℕ} {f : ℕ → ℕ}

structure Pairing (J W : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f ↑J
  onto : J.image f = W

def charged (J G X : Finset ℕ) (f : ℕ → ℕ) :=
  ((J \ G).filter fun i => f i ∈ X).card

theorem imageOfSize (eq : J.card = W.card) : ∃ f : ℕ → ℕ, J.image f = W := by
  let b := equivOfCardEq eq
  let f := fun i : ℕ => if h : i ∈ J then (b ⟨i,h⟩).val else 0
  refine ⟨f,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simp only [f,dif_pos hj]
    exact (b ⟨j,hj⟩).property
  · intro h
    obtain ⟨j,z⟩ := b.surjective ⟨i,h⟩
    exact mem_image.mpr ⟨j.val,j.property,by
      simp only [f,dif_pos j.property]
      exact congrArg Subtype.val z⟩

theorem prescribedPairing (eq : J.card = W.card) (free : G ⊆ J) (take : Y ⊆ W)
    (size : G.card = Y.card) : ∃ f, Pairing J W f ∧ G.image f = Y := by
  obtain ⟨a,ha⟩ := imageOfSize size
  have rest : (J \ G).card = (W \ Y).card := by
    rw [card_sdiff_of_subset free,card_sdiff_of_subset take,eq,size]
  obtain ⟨b,hb⟩ := imageOfSize rest
  let f := fun i : ℕ => if i ∈ G then a i else b i
  have small : G.image f = Y := (image_congr fun _ h => if_pos h).trans ha
  have paid : (J \ G).image f = W \ Y :=
    (image_congr fun _ h => if_neg (mem_sdiff.mp h).2).trans hb
  have all : J.image f = W := by
    calc
      J.image f = (J \ G ∪ G).image f := by rw [sdiff_union_of_subset free]
      _ = W := by rw [image_union,paid,small,sdiff_union_of_subset take]
  exact ⟨f,⟨card_image_iff.mp (by rw [all,eq]),all⟩,small⟩

theorem chargeIdentity (p : Pairing J W f) (free : G ⊆ J) (sub : X ⊆ W) :
    charged J G X f = (X \ G.image f).card := by
  have inj : Set.InjOn f ↑((J \ G).filter fun i => f i ∈ X) :=
    p.inj.mono fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have out : (W \ G.image f).filter (fun i => i ∈ X) = X \ G.image f := by
    ext i
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  unfold charged
  rw [← card_image_of_injOn inj,← filter_image (f:=f) (p:=fun i => i ∈ X),image_sdiff_of_injOn p.inj free,p.onto,out]

theorem chargeBound (p : Pairing J W f) (free : G ⊆ J) (sub : X ⊆ W) :
    X.card - G.card ≤ charged J G X f := by
  have cover : X ⊆ X \ G.image f ∪ G.image f := by
    intro i h
    by_cases g : i ∈ G.image f
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,g⟩)
  have le := (card_le_card cover).trans (card_union_le ..)
  have b : (G.image f).card ≤ G.card := card_image_le
  rw [chargeIdentity p free sub]
  omega

theorem chargeAttained (eq : J.card = W.card) (free : G ⊆ J) (sub : X ⊆ W) :
    ∃ f, Pairing J W f ∧ charged J G X f = X.card - G.card := by
  rcases le_total G.card X.card with small | large
  · obtain ⟨Y,_,u,c⟩ := exists_subsuperset_card_eq (empty_subset X) (by simp) small
    obtain ⟨f,p,a⟩ := prescribedPairing eq free (u.trans sub) c.symm
    exact ⟨f,p,by rw [chargeIdentity p free sub,a,card_sdiff_of_subset u,c]⟩
  · obtain ⟨Y,l,u,c⟩ := exists_subsuperset_card_eq sub large ((card_le_card free).trans eq.le)
    obtain ⟨f,p,a⟩ := prescribedPairing eq free u c.symm
    exact ⟨f,p,by rw [chargeIdentity p free sub,a,sdiff_eq_empty_iff_subset.mpr l,
      card_empty,Nat.sub_eq_zero_of_le large]⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
