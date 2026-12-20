import IntervalCertificates.GroupWeightBranch

/- The price of meeting the additional incident-label demand.
   Every selected unmatched label can use its cheapest incident
   edge in the residual graph. A selected set has exactly k labels. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V X : Finset ℕ} {H T C : Edges} {r k : ℕ}
variable {w : Finset ℕ → ℤ} {c : ℕ → ℤ} {b : ℤ}

def Offers (H : Edges) (w : Finset ℕ → ℤ) (c : ℕ → ℤ) :=
  ∀ x ∈ verts H, (∃ e ∈ H, x ∈ e ∧ w e = c x) ∧ ∀ e ∈ H, x ∈ e → c x ≤ w e

theorem offersExist (H : Edges) (w : Finset ℕ → ℤ) : ∃ c, Offers H w c := by
  have one (x : ℕ) : ∃ u : ℤ, x ∈ verts H →
      (∃ e ∈ H, x ∈ e ∧ w e = u) ∧ ∀ e ∈ H, x ∈ e → u ≤ w e := by
    by_cases h : x ∈ verts H
    · obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
      have nh : (H.filter fun f => x ∈ f).Nonempty :=
        ⟨e,mem_filter.mpr ⟨he,hx⟩⟩
      obtain ⟨f,hf,least⟩ := exists_min_image _ w nh
      exact ⟨w f,fun _ => ⟨⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2,rfl⟩,
        fun g hg h' => least _ (mem_filter.mpr ⟨hg,h'⟩)⟩⟩
    exact ⟨0,fun j => (h j).elim⟩
  exact ⟨fun x => (one x).choose,fun x => (one x).choose_spec⟩

theorem coreWeightEq (sim : Simple V H) (a : CoreData H T X r k)
    (safe : k ≤ 1 ∨ rank H ≤ r) {g : ℕ → Finset ℕ}
    (pick : ∀ x ∈ X, g x ∈ H ∧ x ∈ g x) (w : Finset ℕ → ℤ) :
    weight w (T ∪ X.image g) = weight w T + ∑ x ∈ X, w (g x) := by
  obtain ⟨inj,dis⟩ := coreRepresentatives sim a safe pick
  unfold weight
  rw [sum_union dis,sum_image inj]

theorem coreCostData (sim : Simple V H) (safe : k ≤ 1 ∨ rank H ≤ r)
    (prices : Offers H w c) :
    pricedCore H w r k b ↔ ∃ T X, CoreData H T X r k ∧
      weight w T + (∑ x ∈ X, c x) ≤ b := by
  constructor
  · rintro ⟨C,sub,core,cheap⟩
    have localSim : Simple V C := fun e h => sim e (sub h)
    obtain ⟨T,X,a⟩ := coreDataOfQuotas localSim core.matched core.labels
    rw [Nat.add_sub_cancel_left] at a
    have copy : CoreData H T X r k := ⟨a.inc.trans sub,a.pairs,a.count,
      a.sub.trans (sdiff_subset_sdiff (labelsMono sub) (Subset.refl _)),a.quota⟩
    have one (x : ℕ) : ∃ e, x ∈ X → e ∈ C ∧ x ∈ e := by
      by_cases h : x ∈ X
      · obtain ⟨e,p,q⟩ := mem_biUnion.mp (mem_sdiff.mp (a.sub h)).1
        exact ⟨e,fun _ => ⟨p,q⟩⟩
      exact ⟨∅,fun j => (h j).elim⟩
    let g := fun x => (one x).choose
    have pick : ∀ x ∈ X, g x ∈ C ∧ x ∈ g x := fun x => (one x).choose_spec
    have localSafe : k ≤ 1 ∨ rank C ≤ r := safe.imp_right (rankMono sub).trans
    obtain ⟨contain,item⟩ := realizeCore localSim a localSafe pick
    have eq := eq_of_subset_of_card_le contain (core.size.trans item.size.symm).le
    rw [← eq,coreWeightEq localSim a localSafe pick] at cheap
    refine ⟨T,X,copy,(add_le_add le_rfl (sum_le_sum ?_)).trans cheap⟩
    intro x hx
    exact (prices x (mem_sdiff.mp (copy.sub hx)).1).2 _ (sub (pick x hx).1) (pick x hx).2
  · rintro ⟨T,X,a,value⟩
    have one (x : ℕ) : ∃ e, x ∈ X → e ∈ H ∧ x ∈ e ∧ w e = c x := by
      by_cases h : x ∈ X
      · obtain ⟨e,p⟩ := (prices x (mem_sdiff.mp (a.sub h)).1).1
        exact ⟨e,fun _ => p⟩
      exact ⟨∅,fun j => (h j).elim⟩
    let g := fun x => (one x).choose
    have pick : ∀ x ∈ X, g x ∈ H ∧ x ∈ g x :=
      fun x h => ⟨((one x).choose_spec h).1,((one x).choose_spec h).2.1⟩
    obtain ⟨inc,core⟩ := realizeCore sim a safe pick
    refine ⟨_,inc,core,?_⟩
    have eq : (∑ x ∈ X, w (g x)) = ∑ x ∈ X, c x :=
      sum_congr rfl fun x h => ((one x).choose_spec h).2.2
    rwa [coreWeightEq sim a safe pick,eq]

end
end IntervalCertificates.Acoustic.Capacity.Berge
