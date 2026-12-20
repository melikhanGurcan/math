import IntervalCertificates.GroupWeightCore

/- If there are at most four labels, or at most five edges in H,
   the exact-size value sequence has the midpoint inequality.
   No sign condition on the weights is needed for this exchange. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H A B : Edges} {r t j : ℕ}

def BaseAdmissible (E H : Edges) (r t : ℕ) (L : Edges) : Prop :=
  E ⊆ L ∧ L ⊆ H ∧ r ≤ rank L ∧ t ≤ (verts L).card

theorem fourLabels (sim : Simple V H) (small : V.card ≤ 4) (many : 6 ≤ H.card) :
    2 ≤ rank H := by
  have sub : H ⊆ powersetCard 2 V := fun e h => mem_powersetCard.mpr (sim e h)
  have le := card_le_card sub
  rw [card_powersetCard] at le
  have size : V.card = 4 := by
    have cases : V.card = 0 ∨ V.card = 1 ∨ V.card = 2 ∨ V.card = 3 ∨ V.card = 4 := by omega
    rcases cases with h | h | h | h | h
    · rw [h] at le; change H.card ≤ 0 at le; omega
    · rw [h] at le; change H.card ≤ 0 at le; omega
    · rw [h] at le; change H.card ≤ 1 at le; omega
    · rw [h] at le; change H.card ≤ 3 at le; omega
    exact h
  have full : H = powersetCard 2 V := eq_of_subset_of_card_le sub
    (by rw [card_powersetCard,size]; exact many)
  obtain ⟨e,_,s,c⟩ := exists_subsuperset_card_eq (empty_subset V)
    (by simp : (∅ : Finset ℕ).card ≤ 2) (by omega)
  have edge : e ∈ H := full.symm ▸ (mem_powersetCard.mpr ⟨s,c⟩)
  have other : V \ e ∈ H := by
    rw [full]
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset s,size,c]⟩
  have ne : V \ e ≠ e := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    have g : x ∈ V \ e := h.symm ▸ hx
    exact (mem_sdiff.mp g).2 hx
  have count : ({V \ e,e} : Edges).card = 2 := by simp [ne]
  have pack : Packed id ({V \ e,e} : Edges) := by
    have eq : verts ({V \ e,e} : Edges) = V := by simp [verts,sdiff_union_of_subset s]
    change (verts _).card = 2 * _
    rw [eq,count,size]
  rw [← count]
  exact upper (insert_subset other (singleton_subset_iff.mpr edge)) pack

theorem exchangeOne (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (left : BaseAdmissible E H r t A) (right : BaseAdmissible E H r t B)
    (gap : A.card + 2 ≤ B.card)
    (small : r + (t - 2*r) ≤ 2 ∨ H.card ≤ 5 ∨ V.card ≤ 4) :
    ∃ e ∈ B \ A, BaseAdmissible E H r t (B.erase e) := by
  obtain ⟨a,b,c,d⟩ := left
  obtain ⟨u,v,m,n⟩ := right
  by_cases inc : A ⊆ B
  · have strict : ¬ B ⊆ A := fun h => by have := card_le_card h; omega
    obtain ⟨e,h,k⟩ := not_subset.mp strict
    have sub : A ⊆ B.erase e := fun x g =>
      mem_erase.mpr ⟨fun eq => k (eq ▸ g),inc g⟩
    exact ⟨e,mem_sdiff.mpr ⟨h,k⟩,a.trans sub,(erase_subset _ _).trans v,
      c.trans (rankMono sub),d.trans (card_le_card (labelsMono sub))⟩
  have am := rankMono b
  have bm := rankMono v
  obtain ⟨C,sub,core⟩ := extractCore (V:=V) (fun e h => sim _ (v h)) m n (by omega)
  have size := core.size
  have missing : ¬ B \ A ⊆ C := by
    intro no
    have big := card_le_card no
    have less := card_sdiff_add_card_inter B A
    have strict : (B ∩ A).card < A.card :=
      card_lt_card ⟨inter_subset_right,fun h => inc (h.trans inter_subset_left)⟩
    obtain ⟨U,us,item⟩ := extractCore (V:=V) (fun e h => sim _ (b h)) c d (by omega)
    have l := card_le_card us
    rw [item.size] at l
    have lt : B.card < H.card :=
      card_lt_card ⟨v,fun h => inc (b.trans h)⟩
    have few : V.card ≤ 4 := by omega
    have rank2 := fourLabels sim few (by omega)
    have label := n.trans (card_le_card ((labelsMono v).trans (labelsInside sim)))
    obtain ⟨T,mT,p,z⟩ := matchingOfSize sim (c.trans am)
    have inside := card_le_card (labelsInside (show Simple V T from
      fun e h => sim e (mT h)))
    change (verts T).card = 2 * T.card at p
    omega
  obtain ⟨e,h,k⟩ := not_subset.mp missing
  have keep : C ⊆ B.erase e := fun _ g => mem_erase.mpr ⟨fun eq => k (eq ▸ g),sub g⟩
  have low : E ⊆ B.erase e := fun _ g =>
    mem_erase.mpr ⟨fun eq => (mem_sdiff.mp h).2 (eq ▸ a g),u g⟩
  refine ⟨e,h,low,(erase_subset _ _).trans v,core.matched.trans (rankMono keep),?_⟩
  have labels := core.labels.trans (card_le_card (labelsMono keep))
  omega

theorem sizeMidpoint (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (left : BaseAdmissible E H r t A) (right : BaseAdmissible E H r t B)
    (lo : A.card + 1 = j) (hi : B.card = j+1)
    (small : r + (t - 2*r) ≤ 2 ∨ H.card ≤ 5 ∨ V.card ≤ 4) (w : Finset ℕ → ℤ) :
    ∃ L U, BaseAdmissible E H r t L ∧ BaseAdmissible E H r t U ∧
      L.card = j ∧ U.card = j ∧ weight w L + weight w U = weight w A + weight w B := by
  obtain ⟨e,h,u⟩ := exchangeOne sim safe left right (by omega) small
  obtain ⟨yes,no⟩ := mem_sdiff.mp h
  obtain ⟨a,b,c,d⟩ := left
  have sub := subset_insert e A
  refine ⟨insert e A,B.erase e,⟨a.trans sub,insert_subset (right.2.1 yes) b,
    c.trans (rankMono sub),d.trans (card_le_card (labelsMono sub))⟩,u,?_,?_,?_⟩
  · rwa [card_insert_of_notMem no]
  · rw [card_erase_of_mem yes]; omega
  unfold weight
  rw [sum_insert no,← add_sum_erase B w yes]
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
