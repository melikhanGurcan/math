import IntervalCertificates.CellChain

namespace IntervalCertificates.Pentagons
noncomputable section

/-- Vary a single slope while fixing the surrounding chain at slope two. -/
def singleSlope {m : ℕ} (i : Fin m) (x : ℝ) : Fin m → ℝ :=
  fun j => if j = i then x else 2

/-- Start with zero incoming weights, then activate the extra row. -/
def OuterWitnessLaw : Prop :=
  ∀ {m : ℕ} (i : Fin m) {x : ℝ}, -1 ≤ x → x ≤ 1 →
    ∃ u, NormalAt (singleSlope i x) u ∧
      u (A i.castSucc) = 0 ∧ u (B i.castSucc) = 0 ∧ 0 < u (E i) ∧
      (0 < u (A i.succ) ↔ -1 < x) ∧ (0 < u (B i.succ) ↔ x < 1)

/-- A second block with zero extra weight tests the sign at zero. -/
def InnerWitnessLaw : Prop :=
  ∀ {m : ℕ} (i : Fin m) (hi : i.val + 1 < m) {x : ℝ}, 0 ≤ x → x ≤ 1 →
    ∃ u, NormalAt (singleSlope i x) u ∧
      u (A i.castSucc) = 0 ∧ u (B i.castSucc) = 0 ∧ 0 < u (E i) ∧
      u (E ⟨i.val+1,hi⟩) = 0 ∧ (0 < u (A (⟨i.val+1,hi⟩ : Fin m).succ) ↔ 0 < x)

end
end IntervalCertificates.Pentagons
