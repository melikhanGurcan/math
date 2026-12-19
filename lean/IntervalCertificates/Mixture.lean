import IntervalCertificates.Cells

namespace IntervalCertificates.Pentagons
noncomputable section

/- Each cut either shortens the open interval or prescribes a point in it. -/
private theorem mixInterior (cuts : Finset ℝ) {z l u : ℝ} (h : l < u)
    (hl : ∀ k ∈ cuts, z ≤ k → l < k) (hu : ∀ k ∈ cuts, k ≤ z → k < u) :
    ∃ w : ℝ, l < w ∧ w < u ∧ ∀ k ∈ cuts, SameSide k z w := by
  induction cuts using Finset.induction_on generalizing l u with
  | empty =>
    obtain ⟨w, hw⟩ := exists_between h
    exact ⟨w, hw.1, hw.2, by simp⟩
  | @insert k s _ ih =>
    have hk : k ∈ insert k s := Finset.mem_insert_self _ _
    rcases lt_trichotomy z k with hz | hz | hz
    · obtain ⟨w, hwl, hwu, hw⟩ := ih (lt_min h (hl k hk hz.le))
        (fun a ha => hl a (Finset.mem_insert_of_mem ha))
        (fun a ha e => lt_min (hu a (Finset.mem_insert_of_mem ha) e) (e.trans_lt hz))
      obtain ⟨hwu', hwk⟩ := lt_min_iff.mp hwu
      refine ⟨w, hwl, hwu', ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨iff_of_true hz hwk, iff_of_false (not_lt.mpr hz.le) (not_lt.mpr hwk.le)⟩
      · exact hw a ha
    · subst k
      exact ⟨z, hl z hk le_rfl, hu z hk le_rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · obtain ⟨w, hwl, hwu, hw⟩ := ih (max_lt h (hu k hk hz.le))
        (fun a ha e => max_lt (hl a (Finset.mem_insert_of_mem ha) e) (hz.trans_le e))
        (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      obtain ⟨hwl', hwk⟩ := max_lt_iff.mp hwl
      refine ⟨w, hwl', hwu, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨iff_of_false (not_lt.mpr hz.le) (not_lt.mpr hwk.le), iff_of_true hz hwk⟩
      · exact hw a ha

private theorem mixBelow {x y k p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : x < k) (e : y ≤ k) : (p*x+q*y)/(p+q) < k := by
  rw [div_lt_iff₀ (add_pos hp hq)]
  linarith only [mul_lt_mul_of_pos_left h hp, mul_le_mul_of_nonneg_left e hq.le]

private theorem mixAbove {x y k p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : k ≤ x) (e : k < y) : k < (p*x+q*y)/(p+q) := by
  rw [lt_div_iff₀ (add_pos hp hq)]
  linarith only [mul_le_mul_of_nonneg_left h hp.le, mul_lt_mul_of_pos_left e hq]

private theorem mixOrdered (cuts : Finset ℝ) {x y a b p q : ℝ}
    (hx : ∀ k ∈ cuts, SameSide k x a) (hy : ∀ k ∈ cuts, SameSide k y b)
    (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    ∃ w, a < w ∧ w < b ∧ ∀ k ∈ cuts, SameSide k ((p*x+q*y)/(p+q)) w := by
  apply mixInterior cuts hab
  · intro k hk hz
    by_contra ha
    have h : k ≤ x := le_of_not_gt fun e => ha ((hx k hk).1.mp e)
    exact (not_lt.mpr hz) (mixAbove hp hq h ((hy k hk).2.mpr ((le_of_not_gt ha).trans_lt hab)))
  · intro k hk hz
    by_contra hb
    have h : y ≤ k := le_of_not_gt fun e => hb ((hy k hk).2.mp e)
    exact (not_lt.mpr hz) (mixBelow hp hq ((hx k hk).1.mpr (hab.trans_le (le_of_not_gt hb))) h)

private theorem mixCoincident {x y a k p q : ℝ} (hx : SameSide k x a)
    (hy : SameSide k y a) (hp : 0 < p) (hq : 0 < q) :
    SameSide k ((p*x+q*y)/(p+q)) a := by
  rcases lt_trichotomy a k with h | h | h
  · have hz := mixBelow hp hq (hx.1.mpr h) (hy.1.mpr h).le
    exact ⟨iff_of_true hz h, iff_of_false (not_lt.mpr hz.le) (not_lt.mpr h.le)⟩
  · subst k
    have eq : ∀ t, SameSide a t a → t = a := by
      intro t ht
      exact le_antisymm (le_of_not_gt fun e => lt_irrefl _ (ht.2.mp e))
        (le_of_not_gt fun e => lt_irrefl _ (ht.1.mp e))
    rw [eq _ hx, eq _ hy, ← add_mul, mul_div_cancel_left₀ _ (add_pos hp hq).ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hz := mixAbove hp hq (hx.2.mpr h).le (hy.2.mpr h)
    exact ⟨iff_of_false (not_lt.mpr hz.le) (not_lt.mpr h.le), iff_of_true hz h⟩

/-- Preserve the cell of a weighted mean while prescribing its new first weight.
The second weight is strictly positive, including when the mean lies on a cut. -/
theorem mixtureTransfer {I : Prop} {x y x' y' p q p' : ℝ}
    (hx : SameCell I x x') (hy : SameCell I y y') (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') :
    ∃ q' : ℝ, 0 < q' ∧ SameCell I ((p*x+q*y)/(p+q)) ((p'*x'+q'*y')/(p'+q')) := by
  classical
  let cuts : Finset ℝ := insert (-1) (insert 1 (if I then {0} else ∅))
  have hc : ∀ a b, SameCell I a b ↔ ∀ k ∈ cuts, SameSide k a b := by
    intro a b
    by_cases hi : I <;> simp [cuts, hi, SameCell]
  have ha := (hc _ _).mp hx
  have hb := (hc _ _).mp hy
  by_cases e : x' = y'
  · subst y'
    refine ⟨p', hp', ?_⟩
    rw [← add_mul, mul_div_cancel_left₀ _ (add_pos hp' hp').ne']
    exact (hc _ _).mpr fun k hk => mixCoincident (ha k hk) (hb k hk) hp hq
  have hw : ∃ w, ((x' < w ∧ w < y') ∨ (y' < w ∧ w < x')) ∧
      ∀ k ∈ cuts, SameSide k ((p*x+q*y)/(p+q)) w := by
    rcases lt_or_gt_of_ne e with h | h
    · obtain ⟨w, h₁, h₂, hw⟩ := mixOrdered cuts ha hb hp hq h
      exact ⟨w, Or.inl ⟨h₁, h₂⟩, hw⟩
    · obtain ⟨w, h₁, h₂, hw⟩ := mixOrdered cuts hb ha hq hp h
      rw [add_comm (q*y), add_comm q p] at hw
      exact ⟨w, Or.inr ⟨h₁, h₂⟩, hw⟩
  obtain ⟨w, ht, hw⟩ := hw
  let q' := p'*(w-x')/(y'-w)
  have hq' : 0 < q' := by
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_pos (mul_pos hp' (sub_pos.mpr h₁)) (sub_pos.mpr h₂)
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp' (sub_neg.mpr h₂)) (sub_neg.mpr h₁)
  have hn : y'-w ≠ 0 := sub_ne_zero.mpr (ht.elim (fun h => h.2.ne') (fun h => h.1.ne))
  have he : q'*(y'-w) = p'*(w-x') := div_mul_cancel₀ _ hn
  have hm : (p'*x'+q'*y')/(p'+q') = w := by
    rw [div_eq_iff (add_pos hp' hq').ne']
    linarith only [he]
  refine ⟨q', hq', ?_⟩
  rw [hm]
  exact (hc _ _).mpr hw

end
end IntervalCertificates.Pentagons
