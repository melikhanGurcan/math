import IntervalCertificates.PairedEndpointShiftSize

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Exact minima persist for independently moved rows. An explicit rational
   choice makes all count ratios distinct without changing the counts. -/

variable {s : ℝ → ℝ} {T : Finset ℝ} {i c : ℝ}

theorem shiftFeasible (ok : Admissible T s) (aff : Bool) :
    (∃ n, Pieces (Shifted s c T aff) 1 2 n) ↔ c ≤ 1 := by
  constructor
  · rintro ⟨_,h⟩
    exact shiftPossible h
  intro a
  obtain ⟨n,h⟩ := (feasible (interiorRows ok) aff).mpr a
  exact ⟨n,movePieces ok h⟩

theorem shiftCounts (ok : Admissible T s) (first : i ∈ T)
    (small : ∀ t ∈ T, i ≤ t) (a : c ≤ 1) :
    Minimum (Shifted s c T true) (if c ≤ threshold i then 2*T.card else 2*T.card+1) ∧
    Minimum (Shifted s c T false) (T.card+1) := by
  obtain ⟨p,q⟩ := exactCounts (interiorRows ok) first small a
  exact ⟨⟨movePieces ok p.1, fun _ h => shiftLower ok first small h⟩,
         ⟨movePieces ok q.1, fun _ h => shiftFractional ok h⟩⟩

theorem shiftEndpoint (ok : Admissible T s) :
    Minimum (Shifted s 1 T true) (2*T.card+1) ∧
    Minimum (Shifted s 1 T false) (T.card+1) := by
  rcases T.eq_empty_or_nonempty with e|e
  · subst T
    obtain ⟨p,q⟩ := endpointCounts (interiorRows ok)
    have low {P : ℝ → ℝ → Prop} (n : ℕ) (h : Pieces P 1 2 n) : 1 ≤ n := by
      obtain ⟨_,_,_,_,a,_⟩ := firstLeaf h (by norm_num)
      omega
    exact ⟨⟨movePieces ok p.1,by simpa using low (P := Shifted s 1 ∅ true)⟩,
           ⟨movePieces ok q.1,fun _ h => shiftFractional ok h⟩⟩
  obtain ⟨i,m,h⟩ := exists_min_image T id e
  have d := shiftCounts ok m h (c := 1) le_rfl
  rw [if_neg (belowOne (interiorRows ok _ m).1 (interiorRows ok _ m).2).not_ge] at d
  exact d

def distinctRatio (t : ℝ) : ℝ := (1+t)/2

theorem distinctCounts (valid : Interior T) :
    Function.Injective distinctRatio ∧ (∀ t ∈ T, 1 < distinctRatio t ∧ distinctRatio t < 2) ∧
    Minimum (Shifted distinctRatio 1 T true) (2*T.card+1) ∧
    Minimum (Shifted distinctRatio 1 T false) (T.card+1) := by
  have inside (t : ℝ) (m : t ∈ T) : 1 < distinctRatio t ∧ distinctRatio t < t := by
    unfold distinctRatio
    constructor <;> linarith [(valid _ m).1]
  have ok : Admissible T distinctRatio :=
    fun t m => ⟨(inside t m).1.le,(inside t m).2,(valid t m).2⟩
  refine ⟨?_,fun t m => ⟨(inside t m).1,(inside t m).2.trans (valid _ m).2⟩,shiftEndpoint ok⟩
  intro x y h
  unfold distinctRatio at h
  linarith

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
