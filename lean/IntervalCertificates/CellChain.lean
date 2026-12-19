import IntervalCertificates.Cells

/- Transport every realizable support along a finite chain. The outgoing
   weights of a block are the actual incoming weights of its successor.
   Normalize only once, after the last transition. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

/-- A local extension must work for any prescribed replacement input
    in the same pair cell. The last block may forget the output order. -/
def TransferLaw : Prop :=
  ∀ {I : Prop} {t t' a b a' b' c d e : ℝ},
    SameCell I t t' → PairCell True a b a' b' →
    0 ≤ a → 0 ≤ b → 0 ≤ a' → 0 ≤ b' → 0 ≤ c → 0 ≤ d → 0 ≤ e →
    LinkAt t a b c d e →
    ∃ c' d' e' : ℝ, 0 ≤ c' ∧ 0 ≤ d' ∧ 0 ≤ e' ∧ (0 < e ↔ 0 < e') ∧
      PairCell I c d c' d' ∧ LinkAt t' a' b' c' d' e'

variable {m : ℕ}

/-- Positive rescaling preserves both equations in every block and the
    complete set of active rows. -/
theorem normalizeRaw {t : Fin m → ℝ} (u : Weights m) (hu : ∀ r, 0 ≤ u r)
    (hb : BalancedAt t u) (hne : ∃ r, 0 < u r) :
    ∃ v, NormalAt t v ∧ rows v = rows u := by
  obtain ⟨r, hr⟩ := hne
  have hsum : 0 < ∑ i, u i := sum_pos' (fun i _ => hu i) ⟨r, mem_univ _, hr⟩
  let k := (∑ i, u i)⁻¹
  have hk : 0 < k := inv_pos.mpr hsum
  refine ⟨fun i => k * u i, ⟨fun i => mul_nonneg hk.le (hu i), ?_, ?_⟩, ?_⟩
  · intro i
    constructor
    · linarith only [congrArg (fun x => k * x) (hb i).1]
    · linarith only [congrArg (fun x => k * x) (hb i).2]
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  · exact filter_congr fun _ _ => mul_pos_iff_of_pos_left hk

private theorem followChain (T : Fin (m+1) → Type)
    (R : ∀ i : Fin m, T i.castSucc → T i.succ → Prop) (start : T 0)
    (step : ∀ i p, ∃ q, R i p q) :
    ∃ f : ∀ i, T i, ∀ i, R i (f i.castSucc) (f i.succ) := by
  let f := Fin.induction (motive := T) start (fun i p => Classical.choose (step i p))
  refine ⟨f, fun i => ?_⟩
  unfold f
  rw [Fin.induction_succ]
  exact Classical.choose_spec (step i (f i.castSucc))

private theorem carryRows (law : TransferLaw) {s t : Fin m → ℝ}
    (h : SamePartition s t) (u : Weights m) (hu : NormalAt s u) :
    ∃ v, NormalAt t v ∧ rows v = rows u := by
  let T := fun i : Fin (m+1) =>
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ PairCell (i.val < m) (u (A i)) (u (B i)) p.1 p.2}
  let R := fun (i : Fin m) (p : T i.castSucc) (q : T i.succ) =>
    ∃ e : ℝ, 0 ≤ e ∧ (0 < u (E i) ↔ 0 < e) ∧ LinkAt (t i) p.val.1 p.val.2 q.val.1 q.val.2 e
  have start : T 0 := ⟨(u (A 0), u (B 0)), hu.1 _, hu.1 _,
    Iff.rfl, Iff.rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have step : ∀ i p, ∃ q, R i p q := by
    intro i p
    have hp := p.property.2.2
    obtain ⟨c, d, e, hc, hd, he, he', hcd, hl⟩ :=
      law (h i) ⟨hp.1, hp.2.1, fun _ => hp.2.2 i.isLt⟩ (hu.1 _) (hu.1 _)
        p.property.1 p.property.2.1 (hu.1 _) (hu.1 _) (hu.1 _) (hu.2.1 i)
    exact ⟨⟨(c, d), hc, hd, hcd⟩, e, he, he', hl⟩
  obtain ⟨f, hf⟩ := followChain T R start step
  let e := fun i => Classical.choose (hf i)
  have he := fun i => Classical.choose_spec (hf i)
  let w : Weights m := Sum.elim (fun i => (f i).val.1)
    (Sum.elim (fun i => (f i).val.2) e)
  have hw : ∀ r, 0 ≤ w r ∧ (0 < u r ↔ 0 < w r) := by
    rintro (i | i | i)
    · exact ⟨(f i).property.1, (f i).property.2.2.1⟩
    · exact ⟨(f i).property.2.1, (f i).property.2.2.2.1⟩
    · exact ⟨(he i).1, (he i).2.1⟩
  have hne : ∃ r, 0 < w r := by
    by_contra hzero
    have hsum : ∑ r, u r = 0 := sum_eq_zero fun r _ =>
      le_antisymm (le_of_not_gt fun hr => hzero ⟨r, (hw r).2.mp hr⟩) (hu.1 r)
    exact one_ne_zero (hu.2.2.symm.trans hsum)
  obtain ⟨v, hv, hrows⟩ := normalizeRaw (t := t) w (fun r => (hw r).1)
    (fun i => (he i).2.2) hne
  exact ⟨v, hv, hrows.trans (filter_congr fun r _ => (hw r).2.symm)⟩

/-- A one-block transfer law transports the entire support family in both
    directions for chains of arbitrary finite length, including length zero. -/
theorem chainTransport (law : TransferLaw) {s t : Fin m → ℝ}
    (h : SamePartition s t) : SameSupports s t := by
  intro S
  constructor
  · rintro ⟨u, hu, hS⟩
    obtain ⟨v, hv, e⟩ := carryRows law h u hu
    exact ⟨v, hv, e.trans hS⟩
  · rintro ⟨v, hv, hS⟩
    have ht : SamePartition t s := fun i => cellSymm (h i)
    obtain ⟨u, hu, e⟩ := carryRows law ht v hv
    exact ⟨u, hu, e.trans hS⟩

end
end IntervalCertificates.Pentagons
