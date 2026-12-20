import IntervalCertificates.GroupFamily

/- The same seed forest works in all three extremal families. Adding
arbitrary edges from the chosen family preserves the matching bound. -/
namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
noncomputable section

variable {n t k Q e : ℕ} {A U : Finset (Finset ℕ)} {C T : Finset ℕ}

def seed (t k : ℕ) := (range (t-k)).image (Isolated.edge k)

theorem seedLabels (kp : 0 < k) (size : 2*k ≤ t) :
    (seed t k).biUnion id = range t := by
  unfold seed
  rw [image_biUnion]
  change (range (t-k)).biUnion (Isolated.edge k) = _
  rw [edgeLabels kp (by omega),Nat.add_sub_of_le (by omega)]

theorem seedSmall (t k : ℕ) : (seed t k).card ≤ t-k :=
  card_image_le.trans_eq (card_range _)

structure Reservoir (n t k Q : ℕ) (A : Finset (Finset ℕ)) : Prop where
  pairsOnly : A ⊆ (range n).powersetCard 2
  total : A.card = Q
  contains : seed t k ⊆ A
  bound : ∀ U ⊆ A, Packed id U → U.card ≤ k

theorem grow (kp : 0 < k) (size : 2*k ≤ t) (h : Reservoir n t k Q A)
    (lo : t-k ≤ e) (hi : e ≤ Q) :
    ∃ b, Graph n b ∧ b.m = e ∧ t ≤ b.v ∧ b.ν = k := by
  obtain ⟨W,sw,wa,m⟩ := exists_subsuperset_card_eq h.contains
    ((seedSmall t k).trans lo) (hi.trans_eq h.total.symm)
  obtain ⟨U,u⟩ := maxPairs id W
  refine ⟨_,familyGraph (wa.trans h.pairsOnly) u,m,?_,?_⟩
  · have v := card_le_card (biUnion_subset_biUnion_of_subset_left id sw)
    rw [seedLabels kp size,card_range] at v
    exact v
  change U.card = k
  obtain ⟨T,ts,p,c⟩ := extractPacking id (seed t k)
    (fun _ i => (mem_powersetCard.mp (h.pairsOnly (h.contains i))).2.le)
  rw [seedLabels kp size,card_range] at c
  have a := seedSmall t k
  have b := u.2.2 T (ts.trans sw) p
  have j := h.bound U (u.1.trans wa) u.2.1
  omega

theorem trim (h : Reservoir n t k Q A) (hi : e ≤ Q) :
    ∃ b, Graph n b ∧ b.m = e ∧ b.ν ≤ k := by
  obtain ⟨W,_,wa,m⟩ := exists_subsuperset_card_eq (empty_subset A) (by simp)
    (hi.trans_eq h.total.symm)
  obtain ⟨U,u⟩ := maxPairs id W
  exact ⟨_,familyGraph (wa.trans h.pairsOnly) u,m,h.bound U (u.1.trans wa) u.2.1⟩

end
end IntervalCertificates.Acoustic.Capacity.Construction
