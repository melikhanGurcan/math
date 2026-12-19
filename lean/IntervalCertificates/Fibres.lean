import IntervalCertificates.Marks
import IntervalCertificates.Spectrum

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

namespace Recognizer

variable {m : ℕ}

private def flag (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private def hit (w : Word m) (i : Fin (m+1)) :=
  flag (w i = .c ∧ leftA w i ∧ rightB w i)

private theorem sumHit (w : Word m) :
    acbCount w = ∑ i, hit w i := by rfl

private def penalty (w : Word (m+1)) : ℕ :=
  flag (tip (prior w) = .c ∧ leftA (prior w) (Fin.last m) ∧ tip w = .b)

private theorem hitCast (w : Word (m+1)) (i : Fin (m+1)) :
    hit w i.castSucc = hit (prior w) i +
      if i = Fin.last m then penalty w else 0 := by
  unfold hit
  rw [leftCast, rightCast]
  by_cases hi : i = Fin.last m
  · subst i
    simp only [rightLast, true_and, false_or, if_true, and_false,
      show flag False = 0 by simp [flag], zero_add]
    rfl
  · simp only [hi, false_and, or_false, if_false, add_zero]
    rfl

private theorem splitHits (w : Word (m+1)) :
    acbCount w = acbCount (prior w) + penalty w := by
  have endHit : hit w (Fin.last (m+1)) = 0 := by simp [hit, rightLast, flag]
  rw [sumHit, sumHit, Fin.sum_univ_castSucc, endHit, add_zero]
  simp only [hitCast, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

private def b (w : Word m) := settled w ∧ tip w = .b
private def c (w : Word m) := settled w ∧ tip w = .c

private theorem splitY (w : Word m) : y w ↔ b w ∨ c w := by
  unfold y b c
  cases tip w <;> simp

private theorem stepB (w : Word (m+1)) :
    b w ↔ ((b (prior w) ∨ z (prior w)) ∧ tip w = .b) ∨
      (c (prior w) ∧ tip w = .b) := by
  have hb : b w ↔ y w ∧ tip w = .b := by
    unfold y b
    cases tip w <;> simp
  rw [hb,(oneStep w).2.1,splitY (prior w)]
  cases tip w <;> simp
  tauto

private theorem stepC (w : Word (m+1)) :
    c w ↔ x (prior w) ∧ tip w = .c := by
  have hc : c w ↔ y w ∧ tip w = .c := by
    unfold y c
    cases tip w <;> simp
  rw [hc,(oneStep w).2.1]
  cases tip w <;> simp

private theorem payC (w : Word (m+1)) (h : c (prior w) ∧ tip w = .b) :
    acbCount w = acbCount (prior w) + 1 := by
  have ha := ((settledIff _).mp h.1.1).2 h.1.2
  rw [splitHits]
  simp [penalty, flag, ha, h.1.2, h.2]

private theorem freeB (w : Word (m+1)) (h : b (prior w) ∨ z (prior w)) :
    acbCount w = acbCount (prior w) := by
  rw [splitHits]
  have hbad : ¬(tip (prior w) = .c ∧ leftA (prior w) (Fin.last m) ∧ tip w = .b) := by
    rintro ⟨hc,ha,_⟩
    rcases h with h|h
    · rw [h.2] at hc
      cases hc
    · exact h.2 ((settledIff _).mpr ⟨h.1,fun _ => ha⟩)
  simp only [penalty, flag, if_neg hbad, add_zero]

private theorem freeOther (w : Word (m+1)) (h : tip w ≠ .b) :
    acbCount w = acbCount (prior w) := by
  rw [splitHits]
  simp [penalty,flag,h]

private def tally (P : Word m → Prop) (k n : ℕ) :=
  Counted (fun w => P w ∧ acbCount w = k) n

variable {P Q : Word m → Prop} {i j k : ℕ}

private theorem noneCount (h : ∀ w, ¬P w) : Counted P 0 :=
  ⟨[], by simp, by simp [h], rfl⟩

private theorem combine (a : tally P k i) (d : tally Q k j)
    (hj : ∀ w, P w → Q w → False) :
    tally (fun w => P w ∨ Q w) k (i+j) := by
  refine congrCount (join a d (fun w hp hq => hj w hp.1 hq.1)) ?_
  intro w
  tauto

private theorem preserve {T : Word (m+1) → Prop} (a : tally P k i) (p : Letter)
    (spec : ∀ w, T w ↔ P (prior w) ∧ tip w = p)
    (hs : ∀ w, P (prior w) → tip w = p → acbCount w = acbCount (prior w)) :
    tally T k i := by
  refine congrCount (extend a p) ?_
  intro w
  rw [spec]
  constructor
  · rintro ⟨⟨hw,he⟩, ht⟩
    exact ⟨⟨hw,ht⟩,(hs w hw ht).trans he⟩
  · rintro ⟨⟨hw,ht⟩, he⟩
    exact ⟨⟨hw,(hs w hw ht).symm.trans he⟩,ht⟩

private def cb (w : Word (m+1)) := c (prior w) ∧ tip w = .b
private def nb (w : Word (m+1)) := (b (prior w) ∨ z (prior w)) ∧ tip w = .b

private theorem advanceC {f : ℕ → ℕ} (h : ∀ s, tally (m := m) c s (f s)) :
    tally (m := m+1) cb k (shiftMark f k) := by
  cases k with
  | zero =>
    apply noneCount
    rintro w ⟨hw,hk⟩
    rw [payC w hw] at hk
    omega
  | succ k =>
    refine congrCount (extend (h k) .b) ?_
    intro w
    constructor
    · rintro ⟨⟨hw,he⟩,ht⟩
      exact ⟨⟨hw,ht⟩, (payC w ⟨hw,ht⟩).trans (congrArg Nat.succ he)⟩
    · rintro ⟨hw,he⟩
      rw [payC w hw] at he
      exact ⟨⟨hw.1,Nat.succ.inj he⟩,hw.2⟩

private theorem combineB {l : ℕ} (hb : tally (m := m) b k i)
    (hz : tally (m := m) z k j)
    (hc : tally (m := m+1) cb k l) : tally (m := m+1) b k ((i+j)+l) := by
  have h₁ := combine hb hz (fun _ hw hw' => hw'.2 hw.1)
  have h₂ : tally (m := m+1) nb k (i+j) :=
    preserve h₁ .b (fun _ => Iff.rfl) (fun w h _ => freeB w h)
  have hd (w : Word (m+1)) (hu : nb w) (hv : cb w) : False := by
    rcases hu.1 with h|h
    · have : Letter.b = Letter.c := h.2.symm.trans hv.1.2
      cases this
    · exact h.2 hv.1.1
  refine congrCount (combine h₂ hc hd) ?_
  intro w
  rw [stepB]
  rfl

private theorem combineY (hb : tally (m := m) b k i) (hc : tally (m := m) c k j) :
    tally (m := m) y k (i+j) := by
  have hd (w : Word m) (hu : b w) (hv : c w) : False := by
    have : Letter.b = Letter.c := hu.2.symm.trans hv.2
    cases this
  refine congrCount (combine hb hc hd) ?_
  intro w
  rw [splitY]

private theorem zeroHit (w : Word 0) : acbCount w = 0 := by
  rw [sumHit]
  simp [hit,flag,leftA]

private theorem zeroFibre {T : Word 0 → Prop} (a : Counted T i) :
    tally T 0 i := by
  refine congrCount a ?_
  intro w
  simp only [zeroHit, and_true]

private theorem nonzeroFibre {T : Word 0 → Prop} : tally T (k+1) 0 := by
  apply noneCount
  intro w
  simp [zeroHit]

private theorem markedTracks (m k : ℕ) :
    tally (m := m) x k (markedStages m k).1 ∧
    tally (m := m) b k (markedStages m k).2.1 ∧
    tally (m := m) c k (markedStages m k).2.2.1 ∧
    tally (m := m) z k (markedStages m k).2.2.2 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      obtain ⟨hx,hy,hz⟩ := startCounts
      have noC (w : Word 0) : ¬ c w := by
        rintro ⟨hs,ht⟩
        have := ((settledIff _).mp hs).2 ht
        simp [leftA] at this
      have hb : Counted (m := 0) b 1 := by
        refine congrCount hy ?_
        intro w
        rw [splitY]
        simp [noC]
      exact ⟨zeroFibre hx,zeroFibre hb,zeroFibre (noneCount noC),zeroFibre hz⟩
    | succ k =>
      exact ⟨nonzeroFibre,nonzeroFibre,nonzeroFibre,nonzeroFibre⟩
  | succ m ih =>
    obtain ⟨hx,hb,hc,hz⟩ := ih k
    have hy := combineY hb hc
    have hxy := combine hx hy (fun _ a b => b.2 a.2)
    have hcb := advanceC (m := m) (k := k)
      (f := fun j => (markedStages m j).2.2.1) (fun j => (ih j).2.2.1)
    refine ⟨preserve hxy .a (fun w => (oneStep w).1) ?_,combineB hb hz hcb,
      preserve hx .c stepC ?_,preserve hy .c (fun w => (oneStep w).2.2) ?_⟩
    all_goals
      intro w _ h
      exact freeOther w (by simp [h])

/-- At every degree, retain the three settled final states. -/
theorem accepted (m k : ℕ) :
    Counted (fun w : Word m => Legal w ∧ Essential w ∧ acbCount w = k)
      (markedTotal m k) := by
  obtain ⟨hx,hb,hc,_⟩ := markedTracks m k
  have hxy := combine hx (combineY hb hc) (fun _ a b => b.2 a.2)
  refine congrCount hxy ?_
  intro w
  unfold x y settled
  by_cases h : tip w = .a <;> simp [h,and_assoc]

end Recognizer

/-- The coefficient with k occurrences counts legal essential words
    containing exactly k copies of ACB. -/
theorem essentialFibreCount (m k : ℕ) :
    Nonempty ({w : Word m // Legal w ∧ Essential w ∧ acbCount w = k} ≃
      Fin (markedTotal m k)) :=
  Recognizer.fromCount (Recognizer.accepted m k)

end
end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.essentialFibreCount
