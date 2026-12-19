import IntervalCertificates.BoxDual

/- The whole primal optimal face stays fixed while the shortest dual
   certificate changes. The free coordinate is read from rows 20 and 21. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def segmentPoint (y : ℝ) : Fin 6 → ℝ :=
  ![-409/54, y, 397/54, -5, -34/21, -16/27]

/-- The same closed primal segment works for every upper extension h ≥ 1. -/
theorem optimalSegment {a b l h s : ℝ} {x : Fin 6 → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 1 ≤ h) :
    (shifted (1/2) 7 a b l h s x ∧ s ≤ 41/14) ↔
    s = 41/14 ∧ 197/378 ≤ x 1 ∧ x 1 ≤ 2411/378 ∧ x = segmentPoint (x 1) := by
  constructor
  · rintro ⟨hy,hs⟩
    have cap := (hy.2 0 (.inl rfl)).2
    have bot := (hy.2 2 (.inr (.inl rfl))).1
    change x 0 ≤ 118/27 - 89*(1/2)/9 - 7 at cap
    change 155/27 - 97*(1/2)/9 + 7 ≤ x 2 at bot
    have f := hy.1.2
    have c6 := f ⟨6,by decide⟩
    have c17 := f ⟨17,by decide⟩
    have c18 := f ⟨18,by decide⟩
    have c20 := f ⟨20,by decide⟩
    have c21 := f ⟨21,by decide⟩
    have c24 := f ⟨24,by decide⟩
    norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,sharedRows,sharedW,
      sharedB] at c6 c17 c18 c20 c21 c24
    try simp +decide at c6 c17 c18 c20 c21 c24
    have es : s = 41/14 := by linarith only [cap,bot,c6,c17,c18,c24,hs]
    have e0 : x 0 = -409/54 := by linarith only [cap,bot,c6,c17,c18,c24,es]
    have e2 : x 2 = 397/54 := by linarith only [cap,bot,c6,c17,c18,c24,es]
    have e3 : x 3 = -5 := by linarith only [e0,e2,c6,c17,c18,c24,es]
    have e4 : x 4 = -34/21 := by linarith only [e0,e2,e3,c17,c18,c24,es]
    have e5 : x 5 = -16/27 := by linarith only [e0,e2,e3,e4,c17,c18,c24,es]
    refine ⟨es,by linarith only [e3,e4,e5,c20,es],by linarith only [e3,e4,e5,c21,es],?_⟩
    funext j
    fin_cases j
    · exact e0
    · rfl
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · rintro ⟨rfl,lo,hi,e⟩
    refine ⟨?_,le_rfl⟩
    rw [e]
    refine ⟨⟨by norm_num,?_⟩,?_⟩
    · intro i
      fin_cases i <;> norm_num [sharedRhs,dot,Fin.sum_univ_succ,realRows,castVec,
        sharedRows,sharedW,sharedB,segmentPoint] <;> (try simp +decide) <;> linarith only [lo,hi]
    · rintro j (rfl|rfl|rfl)
      · change 118/27 - 89*(1/2)/9 - 7 - a ≤ -409/54 ∧
          (-409:ℝ)/54 ≤ 118/27 - 89*(1/2)/9 - 7
        constructor <;> linarith only [ha]
      · change 155/27 - 97*(1/2)/9 + 7 ≤ (397:ℝ)/54 ∧
          (397:ℝ)/54 ≤ 155/27 - 97*(1/2)/9 + 7 + b
        constructor <;> linarith only [hb]
      · change 44*(1/2)/9 - 109/27 - l ≤ -16/27 ∧
          (-16:ℝ)/27 ≤ 44*(1/2)/9 - 109/27 + h
        constructor <;> linarith only [hl,hh]

end
end IntervalCertificates.Axis.DelayBox
