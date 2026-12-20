import IntervalCertificates.PairedEndpointAnchor

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Ignore any initial singleton leaves. A missing unit on the first
   positive interval forces one additional piece globally. -/

variable {T : Finset ℝ} {c i u : ℝ} {n : ℕ}

theorem forward {P : ℝ → ℝ → Prop} {l : ℝ} (h : Pieces P l u n) : l ≤ u := by
  induction h with
  | leaf a _ => exact a
  | join _ _ x y => exact x.trans y

theorem firstLeaf {P : ℝ → ℝ → Prop} {l : ℝ} (h : Pieces P l u n) (a : l < u) :
    ∃ x, l < x ∧ P l x ∧ ∃ m < n, x = u ∨ Pieces P x u m := by
  induction h with
  | leaf _ p => exact ⟨_,a,p,0,by decide,.inl rfl⟩
  | @join l t u b d p q f g =>
    rcases (forward p).eq_or_lt with eq|lt
    · subst t
      obtain ⟨x,o,h,m,s,k⟩ := g a
      exact ⟨x,o,h,m,by omega,k⟩
    obtain ⟨x,o,h,m,s,k⟩ := f lt
    rcases k with e|e
    · subst x
      exact ⟨t,o,h,d,by omega,.inr q⟩
    exact ⟨x,o,h,m+d,by omega,.inr (.join e q)⟩

theorem possible {aff : Bool} (h : Pieces (Cell c T aff) 1 2 n) : c ≤ 1 := by
  obtain ⟨x,a,p,_⟩ := firstLeaf h (by norm_num)
  exact anchorFeasible a p

theorem noCharge (valid : Interior T) (first : i ∈ T) (small : ∀ t ∈ T, i ≤ t)
    (excess : threshold i < c) (a : 1 < u) (h : Cell c T true 1 u) : charge T u = 0 := by
  apply sum_eq_zero
  intro t m
  have k : u < t := by
    rcases lt_trichotomy t u with e|e|e
    · exact (forcedCut (contact h) m (valid _ m).1 (valid _ m).2 (valid _ m).1 e).elim
    · subst t
      have d : threshold u ≤ threshold i :=
        beforeContact (valid _ m).2 (small _ m) (valid _ first).1.le
      exact (excess.not_ge ((anchorTouch a (valid _ m).2 m h).trans d)).elim
    exact e
  simp [units,k.not_gt,k.ne']

theorem extraLower (valid : Interior T) (first : i ∈ T) (small : ∀ t ∈ T, i ≤ t)
    (excess : threshold i < c) (h : Pieces (Cell c T true) 1 2 n) :
    2*T.card+1 ≤ n := by
  have full : charge T 2 = 2*T.card := by
    unfold charge
    calc
      _ = ∑ _t ∈ T, (2:ℕ) := sum_congr rfl fun t m => by simp [units,(valid t m).2]
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨x,a,p,m,s,k⟩ := firstLeaf h (by norm_num)
  have z := noCharge valid first small excess a p
  rcases k with e|e
  · subst x; omega
  have w := affineCharge valid (contacts e)
  omega

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
