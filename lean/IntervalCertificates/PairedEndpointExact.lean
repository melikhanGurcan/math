import IntervalCertificates.PairedEndpointChain

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Sharp transition as the common anchor changes. The nominal target is
   always zero on the anchor row itself. -/

def Minimum (P : ℝ → ℝ → Prop) (k : ℕ) :=
  Pieces P 1 2 k ∧ ∀ n, Pieces P 1 2 n → k ≤ n

variable {T : Finset ℝ} {c i : ℝ}

/-- Feasibility does not depend on the intermediate contacts. -/
theorem feasible (valid : Interior T) (aff : Bool) :
    (∃ n, Pieces (Cell c T aff) 1 2 n) ↔ c ≤ 1 := by
  constructor
  · rintro ⟨_,p⟩
    exact possible p
  intro ok
  cases aff
  · exact ⟨_,(build valid ok).2⟩
  exact ⟨_,(build valid ok).1⟩

/-- Left equality belongs to the cheaper affine regime. The fractional
    optimum remains fixed throughout the feasible range. -/
theorem exactCounts (valid : Interior T) (first : i ∈ T)
    (small : ∀ t ∈ T, i ≤ t) (ok : c ≤ 1) :
    Minimum (Cell c T true) (if c ≤ threshold i then 2*T.card else 2*T.card+1) ∧
    Minimum (Cell c T false) (T.card+1) := by
  obtain ⟨p,q⟩ := build valid ok
  refine ⟨?_,q,fun _ h => fractionalLower valid (contacts h)⟩
  split
  · rename_i e
    exact ⟨saveOne valid first small e,fun _ h => affineLower valid (contacts h)⟩
  rename_i e
  exact ⟨p,fun _ h => extraLower valid first small (lt_of_not_ge e) h⟩

theorem emptyCounts (ok : c ≤ 1) :
    Minimum (Cell c ∅ true) 1 ∧ Minimum (Cell c ∅ false) 1 := by
  have valid : Interior ∅ := fun t m => (notMem_empty t m).elim
  have low {P : ℝ → ℝ → Prop} (n : ℕ) (h : Pieces P 1 2 n) : 1 ≤ n := by
    obtain ⟨_,_,_,_,a,_⟩ := firstLeaf h (by norm_num)
    omega
  obtain ⟨p,q⟩ := build valid ok
  exact ⟨⟨by simpa using p,low⟩,⟨by simpa using q,low⟩⟩

/-- With the anchor set to one, exactly 2M-3 affine pieces and M-1
    fractional pieces are necessary, where M is the number of rows. -/
theorem endpointCounts (valid : Interior T) :
    Minimum (Cell 1 T true) (2*T.card+1) ∧ Minimum (Cell 1 T false) (T.card+1) := by
  rcases T.eq_empty_or_nonempty with e|e
  · subst T
    simpa using emptyCounts (c := 1) le_rfl
  obtain ⟨i,m,h⟩ := exists_min_image T id e
  have e₁ := exactCounts valid m h (c := 1) le_rfl
  rw [if_neg (belowOne (valid _ m).1 (valid _ m).2).not_ge] at e₁
  exact e₁

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
