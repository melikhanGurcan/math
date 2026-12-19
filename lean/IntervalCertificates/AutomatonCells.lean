import IntervalCertificates.AutomatonDefs
import Mathlib.Tactic.FinCases

namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
set_option maxHeartbeats 1400000

theorem digitSlope (k : Fin 7) : digit (slope k) = k := by
  fin_cases k <;> norm_num [digit,slope] <;> rfl

theorem representativeCell (t : ℝ) : SameCell True t (slope (digit t)) := by
  unfold digit
  split_ifs <;> simp [SameCell,SameSide,slope] <;> norm_num <;>
    repeat' (first | constructor | intro _ | linarith)

theorem stateRep (p : Fin 6) :
    0 ≤ left p ∧ 0 ≤ right p ∧ classify (left p) (right p) = p := by
  fin_cases p <;> norm_num [left,right,classify] <;> rfl

theorem pairRep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PairCell True a b (left (classify a b)) (right (classify a b)) := by
  unfold classify
  split_ifs <;> simp [PairCell,left,right] <;> norm_num <;>
    repeat' (first | constructor | intro _ | linarith)

theorem stateCell {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : classify a b = classify c d) : PairCell True a b c d := by
  have h := pairRep ha hb
  rw [he] at h
  have k := pairRep hc hd
  exact ⟨h.1.trans k.1.symm,h.2.1.trans k.2.1.symm,fun i =>
    ⟨(h.2.2 i).1.trans (k.2.2 i).1.symm,(h.2.2 i).2.trans (k.2.2 i).2.symm⟩⟩

theorem cellState {a b c d : ℝ} (h : PairCell True a b c d) :
    classify a b = classify c d := by
  simp only [classify,h.1,h.2.1,(h.2.2 trivial).1,(h.2.2 trivial).2]

theorem labelClassify (a b : ℝ) :
    (0 < a ↔ label (classify a b) = 1 ∨ label (classify a b) = 3) ∧
    (0 < b ↔ label (classify a b) = 2 ∨ label (classify a b) = 3) := by
  unfold classify
  split_ifs <;> simp [label, *]

theorem present (a b : ℝ) :
    classify a b ≠ 0 ↔ 0 < a ∨ 0 < b := by
  unfold classify
  split_ifs <;> simp [*]

/-- Project an actual local cancellation to the canonical representatives. -/
theorem projectLink {t a b c d e : ℝ} {z : Bool} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hz : z = true ↔ 0 < e)
    (hl : LinkAt t a b c d e) : step (digit t) (classify a b) z (classify c d) := by
  obtain ⟨c',d',e',u,v,w,h,j,k⟩ :=
    localTransfer (representativeCell t) (pairRep ha hb) ha hb (stateRep _).1
      (stateRep _).2.1 hc hd he hl
  exact ⟨c',d',e',u,v,w,hz.trans h,(cellState j).symm,k⟩

/-- Lift a representative edge at *any* incoming pair in its state. -/
theorem liftLink {t a b : ℝ} {z : Bool} {p q : Fin 6} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : classify a b = p) (hs : step (digit t) p z q) :
    ∃ c d e : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ (z = true ↔ 0 < e) ∧
      classify c d = q ∧ LinkAt t a b c d e := by
  obtain ⟨c,d,e,hc,hd,he,hz,hq,hl⟩ := hs
  obtain ⟨x,y,j⟩ := stateRep p
  obtain ⟨c',d',e',u,v,w,h,l,k⟩ :=
    localTransfer (cellSymm (representativeCell t)) (stateCell x y ha hb (j.trans hp.symm))
      x y ha hb hc hd he hl
  exact ⟨c',d',e',u,v,w,hz.trans h,(cellState l).symm.trans hq,k⟩

end
end IntervalCertificates.Pentagons.Automaton
