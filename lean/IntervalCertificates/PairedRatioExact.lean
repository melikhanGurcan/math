import IntervalCertificates.PairedRatioEnvelope

/- Sharp numbers of pieces for the family with k distinct contact ratios
   strictly between one and three halves. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

variable {T : Finset ℝ}

/-- The two constructions traverse the contacts together. The next affine
    interval starts at a tangent crossing, the fractional one at a contact. -/
theorem suffixPieces (valid : GoodKnots T) (S : Finset ℝ) (sub : S ⊆ T)
    (i l a : ℝ) (first : i ∈ S) (small : ∀ t ∈ S, i ≤ t)
    (left : 1 ≤ l) (start : 1 ≤ a) (lo : l ≤ i) (sa : a ≤ i)
    (done : ∀ t ∈ T, t ∈ S ∨ (t ≤ l ∧ t ≤ a)) (dom : Dominates T i l) :
    Pieces (FullCell T true) l 2 (2*S.card) ∧ Pieces (FullCell T false) a 2 (S.card+1) := by
  classical
  induction S using Finset.strongInductionOn generalizing i l a with
  | _ S ih =>
    have m := sub first
    have hi : i < 2 := by linarith [(valid i m).2]
    have contact : Dominates T i i := fun t mem => atContact hi (by linarith [(valid t mem).2])
    have firstA : Pieces (FullCell T true) l i 1 := by
      refine .leaf lo (tangentPiece valid m left lo ?_ dom contact)
      intro k mk
      rcases done k mk with h|h
      · exact .inr (small k h)
      exact .inl h.1
    have firstF : Pieces (FullCell T false) a i 1 := by
      refine .leaf sa (fractionalPiece valid start sa hi ?_)
      intro k mk
      rcases done k mk with h|h
      · exact .inr (small k h)
      exact .inl h.2
    have count : S.card = (S.erase i).card + 1 := (card_erase_add_one first).symm
    by_cases e : (S.erase i).Nonempty
    · obtain ⟨j,mj,hj⟩ := exists_min_image (S.erase i) id e
      have ord := small j (mem_erase.mp mj).2
      have next (t : ℝ) (mt : t ∈ T) : t ∈ S.erase i ∨ t ≤ i := by
        rcases done t mt with h|h
        · by_cases eq : t = i
          · exact .inr eq.le
          exact .inl (mem_erase.mpr ⟨eq,h⟩)
        exact .inr (h.1.trans lo)
      have between (t : ℝ) (mt : t ∈ T) : t ≤ i ∨ j ≤ t := by
        rcases next t mt with h|h
        · exact .inr (hj t h)
        exact .inl h
      obtain ⟨x,xi,xj,di,dj⟩ := adjacent valid m (sub (mem_erase.mp mj).2) ord between
      have cover (t : ℝ) (mt : t ∈ T) : t ∈ S.erase i ∨ (t ≤ x ∧ t ≤ i) :=
        (next t mt).imp_right (fun b => ⟨b.trans xi,b⟩)
      have secondA : Pieces (FullCell T true) i x 1 := by
        refine .leaf xi (tangentPiece valid m (left.trans lo) xi ?_ contact di)
        exact fun t mt => (between t mt).imp_right (fun b => xj.trans b)
      obtain ⟨a₁,a₂⟩ := ih _ (erase_ssubset first) ((erase_subset ..).trans sub) j x i
        mj hj (left.trans (lo.trans xi)) (left.trans lo) xj ord cover dj
      exact ⟨by
        rw [show 2*S.card = 1 + 1 + 2*(S.erase i).card by omega]
        exact .join (.join firstA secondA) a₁,
        by
        rw [show S.card+1 = 1 + ((S.erase i).card + 1) by omega]
        exact .join firstF a₂⟩
    have last (t : ℝ) (mt : t ∈ T) : t ≤ i := by
      rcases done t mt with h|h
      · by_contra! bad
        exact e ⟨t,mem_erase.mpr ⟨bad.ne',h⟩⟩
      exact h.1.trans lo
    have right : Dominates T i 2 := fun t mt => afterContact hi (last t mt) hi.le
    have b := tangentPiece valid m (left.trans lo) hi.le
      (fun t mt => .inl (last t mt)) contact right
    have smallCard : S.card = 1 := by simpa [not_nonempty_iff_eq_empty.mp e] using count
    rw [smallCard]
    refine ⟨.join (i := 1) (j := 1) firstA (.leaf hi.le b),
      .join (i := 1) (j := 1) firstF (.leaf hi.le ?_)⟩
    obtain ⟨D,N,_,d,p,q,z,f⟩ := b
    exact ⟨D,N,by simp,d,p,q,z,f⟩

theorem attain (valid : GoodKnots T) (ne : T.Nonempty) :
    Pieces (FullCell T true) 1 2 (2*T.card) ∧ Pieces (FullCell T false) 1 2 (T.card+1) := by
  obtain ⟨i,m,h⟩ := exists_min_image T id ne
  have a := (valid i m).1.le
  refine suffixPieces valid T (Subset.refl _) i 1 1 m h le_rfl le_rfl a a
    (fun _ mt => .inl mt) ?_
  exact fun j mj => beforeContact (by linarith [(valid j mj).2]) (h j mj) a

/-- Exact minima for both types of Bernstein certificate, with the
    target-attaining row included in both constructions. -/
theorem exactSizes (valid : GoodKnots T) (ne : T.Nonempty) :
    (Pieces (FullCell T true) 1 2 (2*T.card) ∧
      ∀ n, Pieces (FullCell T true) 1 2 n → 2*T.card ≤ n) ∧
    (Pieces (FullCell T false) 1 2 (T.card+1) ∧
      ∀ n, Pieces (FullCell T false) 1 2 n → T.card+1 ≤ n) := by
  have a (t) (m : t ∈ T) : 1 < t ∧ t < 2 :=
    ⟨(valid _ m).1,by linarith [(valid _ m).2]⟩
  obtain ⟨x,y⟩ := attain valid ne
  exact ⟨⟨x,fun _ h => affineLower a (dropZero h)⟩,⟨y,fun _ h => fractionalLower a (dropZero h)⟩⟩

end
end IntervalCertificates.Acoustic.Paired.Ratio
