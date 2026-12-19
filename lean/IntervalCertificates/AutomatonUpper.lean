import IntervalCertificates.AutomatonCells

/- Every mask in the table describes an interval of the ordered positive
   states, the single absent state, or the empty set. Verify its outer
   bounds by linear arithmetic after fixing the incoming representative. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def region (n : ℕ) (c d : ℝ) : Prop :=
  if n = 1 then c = 0 ∧ d = 0
  else if n = 2 then 0 < c ∧ d = 0
  else if n = 4 then 0 < d ∧ d < c
  else if n = 6 then d < c
  else if n = 8 then 0 < c ∧ c = d
  else if n = 16 then 0 < c ∧ c < d
  else if n = 28 then 0 < c ∧ 0 < d
  else if n = 30 then 0 < c
  else if n = 32 then c = 0 ∧ 0 < d
  else if n = 48 then c < d
  else if n = 60 then 0 < d
  else if n = 62 then 0 < c+d
  else False

private theorem inMask {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {n : ℕ}
    (h : region n c d) : n.testBit (classify c d).val = true := by
  unfold region at h
  split_ifs at h <;> first | contradiction | subst n
  all_goals
    unfold classify
    split_ifs <;> first | rfl | exfalso; linarith

private theorem ifPaid {k : Fin 7} {p : Fin 6} {c d e : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (hl : LinkAt (slope k) (left p) (right p) c d e) :
    region (mask k p true) c d := by
  fin_cases k <;> fin_cases p
  -- Definitionally reduce each mask to its integer value.
  all_goals
    first
    | change region 0 c d
    | change region 2 c d
    | change region 4 c d
    | change region 6 c d
    | change region 8 c d
    | change region 16 c d
    | change region 28 c d
    | change region 30 c d
    | change region 32 c d
    | change region 48 c d
    | change region 60 c d
    | change region 62 c d
  all_goals
    obtain ⟨h₁,h₂⟩ := hl
    norm_num [left,right,slope] at h₁ h₂
    norm_num [region]
    first | constructor <;> linarith | linarith

private theorem ifUnpaid {k : Fin 7} {p : Fin 6} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : LinkAt (slope k) (left p) (right p) c d 0) :
    region (mask k p false) c d := by
  fin_cases p
  -- Definitionally reduce each mask to its integer value.
  all_goals
    first
    | change region 0 c d
    | change region 1 c d
    | change region 8 c d
    | change region 16 c d
    | change region 32 c d
  all_goals
    obtain ⟨h₁,h₂⟩ := hl
    norm_num [left,right] at h₁ h₂
    norm_num [region]
    first | constructor <;> linarith | linarith

theorem stepToTable {k : Fin 7} {p q : Fin 6} {b : Bool} (h : step k p b q) :
    stepB k p b q = true := by
  obtain ⟨c,d,e,hc,hd,he,hb,rfl,hl⟩ := h
  apply inMask hc hd
  cases b
  · have hz : e = 0 := le_antisymm (le_of_not_gt (fun u => Bool.false_ne_true (hb.mpr u))) he
    subst e
    exact ifUnpaid hc hd hl
  · exact ifPaid hc hd (hb.mp rfl) hl

end
end IntervalCertificates.Pentagons.Automaton
