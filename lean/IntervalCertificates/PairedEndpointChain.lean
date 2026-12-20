import IntervalCertificates.PairedEndpointSteps

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Assemble the local cells in increasing order and count the leaves. -/

variable {T : Finset ℝ} {c i : ℝ}

theorem chain (valid : Interior T) (ok : c ≤ 1)
    (S : Finset ℝ) (sub : S ⊆ T) (lo : 1 ≤ i) (hi : i < 2)
    (small : ∀ t ∈ S, i ≤ t) (done : ∀ t ∈ T, t ≤ i ∨ t ∈ S) :
    Pieces (Cell c T true) i 2 (2*S.card+1) ∧ Pieces (Cell c T false) i 2 (S.card+1) := by
  classical
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · subst S
      have last (t : ℝ) (m : t ∈ T) : t ≤ i :=
        (done t m).resolve_right (notMem_empty t)
      have p := finalStep ok lo hi last
      simp only [card_empty,mul_zero,zero_add]
      exact ⟨.leaf hi.le p,.leaf hi.le (toFraction p)⟩
    obtain ⟨j,m,h⟩ := exists_min_image S id e
    obtain ⟨a,b⟩ := valid j (sub m)
    have o := small j m
    have between (t : ℝ) (mt : t ∈ T) : t ≤ i ∨ j ≤ t :=
      (done t mt).imp_right (fun q => h t q)
    obtain ⟨left,right⟩ := nextStep valid ok lo o b between
    have rest (t : ℝ) (mt : t ∈ T) : t ≤ j ∨ t ∈ S.erase j := by
      rcases done t mt with y|y
      · exact .inl (y.trans o)
      by_cases eq : t = j
      · exact .inl eq.le
      exact .inr (mem_erase.mpr ⟨eq,y⟩)
    obtain ⟨p,q⟩ := ih _ (erase_ssubset m) ((erase_subset ..).trans sub) a.le b
      (fun t mt => h t (mem_erase.mp mt).2) rest
    have count := card_erase_add_one m
    rw [show 2*S.card+1 = 2+(2*(S.erase j).card+1) by omega,
        show S.card+1 = 1+((S.erase j).card+1) by omega]
    exact ⟨.join left p,.join right q⟩

theorem build (valid : Interior T) (ok : c ≤ 1) :
    Pieces (Cell c T true) 1 2 (2*T.card+1) ∧ Pieces (Cell c T false) 1 2 (T.card+1) :=
  chain valid ok T (Subset.refl _) le_rfl (by norm_num)
    (fun t m => (valid t m).1.le) (fun _ m => .inr m)

theorem saveOne (valid : Interior T) (first : i ∈ T)
    (small : ∀ t ∈ T, i ≤ t) (low : c ≤ threshold i) :
    Pieces (Cell c T true) 1 2 (2*T.card) := by
  classical
  obtain ⟨a,b⟩ := valid i first
  have rest (t : ℝ) (mt : t ∈ T) : t ≤ i ∨ t ∈ T.erase i := by
    by_cases e : t = i
    · exact .inl e.le
    exact .inr (mem_erase.mpr ⟨e,mt⟩)
  have ok := low.trans (belowOne a b).le
  have p := (chain valid ok (T.erase i) (erase_subset ..) a.le b
    (fun t mt => small t (mem_erase.mp mt).2) rest).1
  have count := card_erase_add_one first
  rw [show 2*T.card = 1+(2*(T.erase i).card+1) by omega]
  exact .join (firstStep valid first small low) p

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
