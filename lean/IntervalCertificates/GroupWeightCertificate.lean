import IntervalCertificates.GroupWeightLift
import IntervalCertificates.GroupCountDeficit

/- After discarding isolated labels a branch reduces to one priced
   perfect matching. Optimality and infeasibility have separate
   sufficient checks. Neither needs a verified search algorithm. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V J G S : Finset ℕ} {H K P : Edges} {r k : ℕ}
variable {w : Finset ℕ → ℤ} {c : ℕ → ℤ} {b : ℤ}
variable {y : ℕ → ℤ} {z : Finset ℕ → ℤ}

theorem shortBranch (short : (verts H).card < 2*r + k) :
    ¬ pricedCore H w r k b := by
  rintro ⟨_,h,a,_⟩
  exact (not_le_of_gt short) (a.labels.trans (card_le_card (labelsMono h)))

theorem coreMatchingIff (sim : Simple V H) (allUsed : verts H = V)
    (safe : k ≤ 1 ∨ rank H ≤ r) (offers : Offers H w c)
    (dis : Disjoint J V) (size : 2*r + J.card = V.card)
    (paid : G ⊆ J) (num : G.card = k) :
    pricedCore H w r k b ↔ ∃ K, Perfect (V ∪ J) (augmented V J H) K ∧
      weight (incidencePrice V G H w c) K ≤ b := by
  rw [coreCostData sim safe offers]
  constructor
  · rintro ⟨T,X,a,le⟩
    have eq : J.card = (V \ verts T).card := by
      have h := a.pairs
      change (verts T).card = 2 * T.card at h
      rw [card_sdiff_of_subset ((labelsMono a.inc).trans (labelsInside sim)),h,a.count]
      omega
    have take := a.sub
    rw [allUsed] at take
    obtain ⟨f,p,h⟩ := prescribedPairing eq paid take (num.trans a.quota.symm)
    refine ⟨_,liftedPerfect sim dis a.inc a.pairs p,?_⟩
    rwa [incidenceSum sim dis paid a.inc p,h]
  · rintro ⟨K,perfect,le⟩
    obtain ⟨T,f,h,p,m,pair,rfl⟩ := projectCount sim dis size perfect
    rw [incidenceSum sim dis paid h pair] at le
    refine ⟨T,G.image f,⟨h,p,m,?_,?_⟩,le⟩
    · rw [allUsed,← pair.onto]
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (paid hj)
    · rw [card_image_of_injOn (pair.inj.mono (show (↑G : Set ℕ) ⊆ ↑J from
        fun _ hj => paid hj)),num]

theorem checkedCorePrice (sim : Simple V H) (allUsed : verts H = V)
    (safe : k ≤ 1 ∨ rank H ≤ r) (offers : Offers H w c)
    (dis : Disjoint J V) (size : 2*r + J.card = V.card)
    (paid : G ⊆ J) (num : G.card = k)
    (prices : Prices (V ∪ J) (augmented V J H) (incidencePrice V G H w c) y P z)
    (perfect : Perfect (V ∪ J) (augmented V J H) K)
    (tight : (∑ i ∈ V ∪ J, y i) + (∑ A ∈ P, z A) =
      2 * weight (incidencePrice V G H w c) K) :
    pricedCore H w r k b ↔ weight (incidencePrice V G H w c) K ≤ b := by
  rw [coreMatchingIff sim allUsed safe offers dis size paid num]
  constructor
  · rintro ⟨M,m,h⟩
    exact ((doubledOptimal (augmentedSimple sim dis) prices perfect tight).2 M m).trans h
  · exact fun le => ⟨K,perfect,le⟩

theorem checkedCoreFailure (sim : Simple V H) (allUsed : verts H = V)
    (safe : k ≤ 1 ∨ rank H ≤ r) (offers : Offers H w c)
    (dis : Disjoint J V) (size : 2*r + J.card = V.card)
    (paid : G ⊆ J) (num : G.card = k)
    (blocks : ∀ A ∈ P, A ⊆ (V ∪ J) \ S ∧ A.card % 2 = 1 ∧ Separated (augmented V J H) S A)
    (unique : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B)
    (deficit : S.card < P.card) : ¬ pricedCore H w r k b := by
  rw [coreMatchingIff sim allUsed safe offers dis size paid num]
  rintro ⟨M,h,_⟩
  exact partialOddDeficit (augmentedSimple sim dis) blocks unique deficit ⟨M,h⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
