import IntervalCertificates.GroupPacking
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

namespace IntervalCertificates.Acoustic.Capacity
open Finset

variable {E : Edges} {j : ℕ}

theorem Net.full (h : Net E j) : E.card ≤ pairs (verts E).card := by
  have sub : E ⊆ (verts E).powersetCard 2 := by
    intro e he
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_biUnion.mpr ⟨_,he,hx⟩,h.two _ he⟩
  have z := card_le_card sub
  rw [card_powersetCard,Nat.choose_two_right] at z
  exact z

private def stars (C : Finset ℕ) (F : ℕ → Finset ℕ) :=
  C.biUnion fun x => (F x).image fun y => ({x,y} : Finset ℕ)

private theorem starCost (C : Finset ℕ) (F : ℕ → Finset ℕ) :
    (stars C F).card ≤ ∑ x ∈ C, (F x).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem edgeCost (h : Net E j) (W P : Finset ℕ) (pw : P ⊆ W) (_ww : W ⊆ verts E)
    (ind : ∀ x ∈ verts E \ W, ∀ y ∈ verts E \ W, ({x,y} : Finset ℕ) ∉ E) :
    E.card ≤ pairs (W.card-P.card) + (∑ x ∈ P, deg E x) +
      ∑ x ∈ W \ P, ((nbr E x) \ W).card := by
  let D := W \ P
  let G := D.powersetCard 2
  let A := stars P (nbr E)
  let F := fun x => nbr E x \ W
  let B := stars D F
  have ha {x y : ℕ} (ex : ({x,y} : Finset ℕ) ∈ E) (xp : x ∈ P) :
      ({x,y} : Finset ℕ) ∈ A :=
    mem_biUnion.mpr ⟨x,xp,mem_image.mpr ⟨y,inNbr.mpr ex,rfl⟩⟩
  have hb {x y : ℕ} (ex : ({x,y} : Finset ℕ) ∈ E) (xd : x ∈ D) (yn : y ∉ W) :
      ({x,y} : Finset ℕ) ∈ B :=
    mem_biUnion.mpr ⟨x,xd,mem_image.mpr ⟨y,mem_sdiff.mpr ⟨inNbr.mpr ex,yn⟩,rfl⟩⟩
  have sub : E ⊆ G ∪ A ∪ B := by
    intro e he
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (h.two _ he)
    have yx : ({y,x} : Finset ℕ) ∈ E := by rwa [pair_comm]
    simp only [mem_union]
    by_cases xp : x ∈ P
    · exact Or.inl (Or.inr (ha he xp))
    by_cases yp : y ∈ P
    · rw [pair_comm];exact Or.inl (Or.inr (ha yx yp))
    by_cases xw : x ∈ W
    · have xd := mem_sdiff.mpr ⟨xw,xp⟩
      by_cases yw : y ∈ W
      · have yd := mem_sdiff.mpr ⟨yw,yp⟩
        exact Or.inl (Or.inl (mem_powersetCard.mpr ⟨by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl; exact xd; exact yd,h.two _ he⟩))
      exact Or.inr (hb he xd yw)
    by_cases yw : y ∈ W
    · rw [pair_comm];exact Or.inr (hb yx (mem_sdiff.mpr ⟨yw,yp⟩) xw)
    exact False.elim (ind _ (mem_sdiff.mpr ⟨(nodes he).1,xw⟩)
      _ (mem_sdiff.mpr ⟨(nodes he).2,yw⟩) he)
  have g : G.card = pairs (W.card-P.card) := by
    unfold G D
    rw [card_powersetCard,Nat.choose_two_right,card_sdiff_of_subset pw]
    rfl
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add g.le (starCost P (nbr E)))) (starCost D F)))

end IntervalCertificates.Acoustic.Capacity
