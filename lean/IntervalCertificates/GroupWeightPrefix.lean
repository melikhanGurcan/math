import IntervalCertificates.GroupWeightCore

/- Only sets drawn from a cheapest prefix need be examined outside
   the core. Ties in that prefix can be resolved in any fixed order. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {H Q C L X Y : Edges} {w : Finset ℕ → ℤ} {p q : ℕ}

def Cheapest (H Q : Edges) (w : Finset ℕ → ℤ) (q : ℕ) :=
  Q ⊆ H ∧ Q.card = q ∧ ∀ x ∈ Q, ∀ y ∈ H \ Q, w x ≤ w y

theorem weightExchange (a : X.card = Y.card)
    (less : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, w x ≤ w y) :
    weight w X ≤ weight w Y := by
  have size : (X \ Y).card = (Y \ X).card := by
    have b := card_sdiff_add_card_inter X Y
    have c := card_sdiff_add_card_inter Y X
    rw [inter_comm Y X] at c
    omega
  have le : (∑ x ∈ X \ Y, w x) ≤ ∑ y ∈ Y \ X, w y := by
    by_cases h : (X \ Y).Nonempty
    · obtain ⟨x,hx,maximal⟩ := exists_max_image _ w h
      calc
        _ ≤ ∑ _x ∈ X \ Y, w x := sum_le_sum maximal
        _ = ∑ _y ∈ Y \ X, w x := by rw [sum_const,sum_const,size]
        _ ≤ _ := sum_le_sum (less x hx)
    · have e := not_nonempty_iff_eq_empty.mp h
      have f := card_eq_zero.mp (size.symm.trans (by simp [e]))
      simp [e,f]
  have cut : X \ (X ∩ Y) = X \ Y := by ext; simp
  have cut' : Y \ (X ∩ Y) = Y \ X := by ext; simp
  unfold weight
  rw [← sum_sdiff (f:=w) (show X ∩ Y ⊆ X from inter_subset_left),
      ← sum_sdiff (f:=w) (show X ∩ Y ⊆ Y from inter_subset_right),cut,cut']
  exact add_le_add le le_rfl

theorem cheapestExists (H : Edges) (w : Finset ℕ → ℤ) (enough : q ≤ H.card) :
    ∃ Q, Cheapest H Q w q := by
  obtain ⟨Q,a,least⟩ := exists_min_image _ (weight w) (powersetCard_nonempty.mpr enough)
  obtain ⟨b,c⟩ := mem_powersetCard.mp a
  refine ⟨Q,b,c,?_⟩
  intro x hx y hy
  obtain ⟨m,n⟩ := mem_sdiff.mp hy
  have miss : y ∉ Q.erase x := fun h => n (mem_of_mem_erase h)
  have size : (insert y (Q.erase x)).card = q := by
    rw [card_insert_of_notMem miss,card_erase_of_mem hx]
    have pos := card_pos.mpr ⟨x,hx⟩
    omega
  have l := least _ (mem_powersetCard.mpr ⟨insert_subset m ((erase_subset x Q).trans b),size⟩)
  unfold weight at l
  rw [sum_insert miss,← add_sum_erase _ w hx] at l
  exact le_of_add_le_add_right l

theorem exchangeFill (a : Cheapest H Q w q) (inside : C ⊆ L)
    (high : L ⊆ H) (quota : q ≤ L.card) (size : C.card = p)
    (pos : ∀ e ∈ H, 0 ≤ w e) :
    ∃ R ⊆ Q, R.card = q - p ∧ Disjoint C R ∧ weight w (C ∪ R) ≤ weight w L := by
  have le : q - p ≤ (L \ C).card := by rw [card_sdiff_of_subset inside,size]; omega
  obtain ⟨T,_,u,v⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) le
  have left : T ∩ Q ⊆ Q \ C := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (u (mem_inter.mp h).1)).2⟩
  have ub : q - p ≤ (Q \ C).card := by
    have f := card_sdiff_add_card_inter Q C
    have i := card_le_card (show Q ∩ C ⊆ C from inter_subset_right)
    rw [a.2.1] at f
    omega
  have lb : (T ∩ Q).card ≤ q - p :=
    (card_le_card (show T ∩ Q ⊆ T from inter_subset_left)).trans v.le
  obtain ⟨R,l,b,z⟩ := exists_subsuperset_card_eq left lb ub
  have cheap : weight w R ≤ weight w T := by
    apply weightExchange (z.trans v.symm)
    intro x hx y hy
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    exact a.2.2 x (mem_sdiff.mp (b (mem_sdiff.mp hx).1)).1 y
      (mem_sdiff.mpr ⟨high (mem_sdiff.mp (u m)).1,
        fun h => n (l (mem_inter.mpr ⟨m,h⟩))⟩)
  have dis : Disjoint C R := disjoint_left.mpr fun _ m h => (mem_sdiff.mp (b h)).2 m
  have dis' : Disjoint C T := disjoint_left.mpr fun _ m h => (mem_sdiff.mp (u h)).2 m
  have smaller := weightMono pos (union_subset inside (u.trans sdiff_subset)) high
  refine ⟨R,b.trans sdiff_subset,z,dis,?_⟩
  unfold weight at *
  rw [sum_union dis]
  rw [sum_union dis'] at smaller
  exact (add_le_add le_rfl cheap).trans smaller

end
end IntervalCertificates.Acoustic.Capacity.Berge
