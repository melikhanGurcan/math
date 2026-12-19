import IntervalCertificates.AutomatonCells
import IntervalCertificates.PrefixBarrier

/- Project a normalized real cancellation onto local representative edges,
   or follow any such path while matching actual shared pairs. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open Finset
set_option maxHeartbeats 1500000

variable {m : ℕ} {t : Fin m → ℝ} {S : Finset (Row m)}

def LocalPath (w : Fin m → Fin 7) (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) : Prop :=
  ∀ i, step (w i) (p i.castSucc) (b i) (p i.succ)

private theorem readAt {p : Fin (m+1) → Fin 6} {b : Fin m → Bool} {u : Weights m}
    (hp : ∀ i, classify (u (A i)) (u (B i)) = p i)
    (hb : ∀ i, b i = true ↔ 0 < u (E i)) :
    readRows p b = rows u := by
  classical
  apply filter_congr
  rintro (i | i | i) _
  · rw [Sum.elim_inl]
    change (label (p i) = 1 ∨ label (p i) = 3) ↔ 0 < u (A i)
    rw [← hp i]
    exact (labelClassify _ _).1.symm
  · change (label (p i) = 2 ∨ label (p i) = 3) ↔ 0 < u (B i)
    rw [← hp i]
    exact (labelClassify _ _).2.symm
  · exact hb i

private theorem lastPair {u : Weights m} (h : NormalAt t u) :
    classify (u (A (Fin.last m))) (u (B (Fin.last m))) ≠ 0 := by
  rw [present]
  by_contra hzero
  push_neg at hzero
  have h0 : pairMass u (Fin.last m) = 0 := by
    unfold pairMass
    linarith only [hzero.1,hzero.2,h.1 (A (Fin.last m)),h.1 (B (Fin.last m))]
  obtain ⟨g,j⟩ := vanishedPrefix h h0
  have hz : ∑ r, u r = 0 := by
    apply sum_eq_zero
    rintro (i | i | i) _
    · exact (g i (Fin.le_last _)).1
    · exact (g i (Fin.le_last _)).2
    · exact j i (Fin.le_last _)
  exact one_ne_zero (h.2.2.symm.trans hz)

private theorem realToLocal {u : Weights m} (h : NormalAt t u) :
    ∃ p b, LocalPath (digit ∘ t) p b ∧ p (Fin.last m) ≠ 0 ∧ readRows p b = rows u := by
  let p := fun i => classify (u (A i)) (u (B i))
  let b := fun i => decide (0 < u (E i))
  have bitEq : ∀ i, b i = true ↔ 0 < u (E i) := fun _ => decide_eq_true_iff
  exact ⟨p,b,fun i => projectLink (h.1 _) (h.1 _) (h.1 _) (h.1 _) (h.1 _)
    (bitEq i) (h.2.1 i), lastPair h, readAt (fun _ => rfl) bitEq⟩

private theorem localToReal {p : Fin (m+1) → Fin 6} {b : Fin m → Bool}
    (hp : LocalPath (digit ∘ t) p b) (hl : p (Fin.last m) ≠ 0) :
    ∃ u, NormalAt t u ∧ rows u = readRows p b := by
  let T := fun i : Fin (m+1) =>
    {v : ℝ × ℝ // 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ classify v.1 v.2 = p i}
  let R := fun (i : Fin m) (x : T i.castSucc) (y : T i.succ) =>
    ∃ e : ℝ, 0 ≤ e ∧ (b i = true ↔ 0 < e) ∧
      LinkAt (t i) x.val.1 x.val.2 y.val.1 y.val.2 e
  have next : ∀ i x, ∃ y, R i x y := by
    intro i x
    obtain ⟨c,d,e,hc,hd,he,hb,hq,h⟩ :=
      liftLink x.property.1 x.property.2.1 x.property.2.2 (hp i)
    exact ⟨⟨(c,d),hc,hd,hq⟩, e,he,hb,h⟩
  let first : T 0 := ⟨(left (p 0),right (p 0)),stateRep _⟩
  let f := Fin.induction (motive := T) first (fun i x => Classical.choose (next i x))
  have hf : ∀ i, R i (f i.castSucc) (f i.succ) := by
    intro i
    unfold f
    rw [Fin.induction_succ]
    exact Classical.choose_spec (next i (f i.castSucc))
  let e := fun i => Classical.choose (hf i)
  have he := fun i => Classical.choose_spec (hf i)
  let u : Weights m := Sum.elim (fun i => (f i).val.1)
    (Sum.elim (fun i => (f i).val.2) e)
  have uState : ∀ i, classify (u (A i)) (u (B i)) = p i := fun i => (f i).property.2.2
  have nn : ∀ r, 0 ≤ u r := by
    rintro (i | i | i)
    · exact (f i).property.1
    · exact (f i).property.2.1
    · exact (he i).1
  have pos : ∃ r, 0 < u r := by
    rw [← uState] at hl
    rcases (present _ _).mp hl with h | h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨v,hv,hr⟩ := normalizeRaw (t := t) u nn (fun i => (he i).2.2) pos
  exact ⟨v,hv,hr.trans (readAt uState (fun i => (he i).2.1)).symm⟩

theorem localPathIff : (∃ u, NormalAt t u ∧ rows u = S) ↔
    ∃ p b, LocalPath (digit ∘ t) p b ∧ p (Fin.last m) ≠ 0 ∧ readRows p b = S := by
  constructor
  · rintro ⟨u,h,rfl⟩
    exact realToLocal h
  · rintro ⟨p,b,hp,hl,rfl⟩
    exact localToReal hp hl

theorem bitsOfRows {u : Weights m} {p : Fin (m+1) → Fin 6} {b : Fin m → Bool}
    (h : rows u = readRows p b) :
    (univ.filter fun i => 0 < u (E i)) = (univ.filter fun i => b i = true) := by
  apply filter_congr
  intro i _
  have he := show E i ∈ rows u ↔ E i ∈ readRows p b by rw [h]
  simpa [rows,readRows,E] using he

end
end IntervalCertificates.Pentagons.Automaton
