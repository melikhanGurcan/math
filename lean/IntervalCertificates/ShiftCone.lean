import IntervalCertificates.BoxDual

/-! The six potentially active model rows admit three basic normalized
certificates. Cancellations on zero-width sides can produce extra entries
but cannot reduce the support contributed by the basic certificates. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ} {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

private theorem sixRowDot
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (v : Fin 26 → ℝ) :
    dot u v = u 0*v 0 + (u 6*v 6 + (u 17*v 17 + (u 18*v 18 +
      (u 23*v 23 + u 24*v 24)))) := by
  let S : Finset (Fin 26) := {0,6,17,18,23,24}
  have e : ∑ i ∈ S, u i * v i = dot u v := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    rw [hz i (fun f => hi (.inl f)) (fun f => hi (.inr (.inl f)))
      (fun f => hi (.inr (.inr (.inl f)))) (fun f => hi (.inr (.inr (.inr (.inl f)))))
      (fun f => hi (.inr (.inr (.inr (.inr (.inl f))))))
      (fun f => hi (.inr (.inr (.inr (.inr (.inr f)))))),zero_mul]
  rw [← e]
  simp +decide [S,Finset.sum_insert]

private theorem sixRowColumn
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (hn : normalized u p q) (j : Fin 6) :
    u 0*realRows sharedRows 0 j + (u 6*realRows sharedRows 6 j +
    (u 17*realRows sharedRows 17 j + (u 18*realRows sharedRows 18 j +
    (u 23*realRows sharedRows 23 j + u 24*realRows sharedRows 24 j)))) + p j - q j = 0 := by
  have e := hn.2.2.2.2 j
  change dot u (fun i => realRows sharedRows i j) + p j - q j = 0 at e
  rw [sixRowDot hz] at e
  exact e

/-- Exact signed side balances before any opposing multipliers are removed. -/
theorem coneComponents (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0) :
    9*u 23 + 7*u 18 = 1 ∧
    u 6 = u 23 + 3*u 18 - 2*u 17 ∧
    u 24 = 2*u 23 + 2*u 18 - u 17 ∧
    p 0 = q 0 + u 0 + 2*u 23 + 3*u 18 - u 17 ∧
    q 2 = p 2 + u 23 + u 17 ∧
    p 5 = q 5 + 3*(u 18 - u 17) := by
  have w := hn.2.2.2.1
  rw [sixRowDot hz] at w
  change u 0 * ((0 : ℚ) : ℝ) + (u 6 * ((0 : ℚ) : ℝ) + (u 17 * ((3 : ℚ) : ℝ) + (u 18 * ((1 : ℚ) : ℝ) + (u 23 * ((3 : ℚ) : ℝ) + u 24 * ((3 : ℚ) : ℝ))))) = 1 at w
  norm_num at w
  have c₀ := sixRowColumn hz hn 0
  have c₂ := sixRowColumn hz hn 2
  have c₃ := sixRowColumn hz hn 3
  have c₄ := sixRowColumn hz hn 4
  have c₅ := sixRowColumn hz hn 5
  rw [hn.2.1.2 3 (by unfold held; decide), hn.2.2.1.2 3 (by unfold held; decide)] at c₃
  rw [hn.2.1.2 4 (by unfold held; decide), hn.2.2.1.2 4 (by unfold held; decide)] at c₄
  change u 0 * ((-1 : ℚ) : ℝ) + (u 6 * ((0 : ℚ) : ℝ) + (u 17 * ((0 : ℚ) : ℝ) + (u 18 * ((-1 : ℚ) : ℝ) + (u 23 * ((0 : ℚ) : ℝ) + u 24 * ((-1 : ℚ) : ℝ))))) + p 0 - q 0 = 0 at c₀
  change u 0 * ((0 : ℚ) : ℝ) + (u 6 * ((0 : ℚ) : ℝ) + (u 17 * ((1 : ℚ) : ℝ) + (u 18 * ((0 : ℚ) : ℝ) + (u 23 * ((1 : ℚ) : ℝ) + u 24 * ((0 : ℚ) : ℝ))))) + p 2 - q 2 = 0 at c₂
  change u 0 * ((0 : ℚ) : ℝ) + (u 6 * ((-1 : ℚ) : ℝ) + (u 17 * ((-1 : ℚ) : ℝ) + (u 18 * ((1 : ℚ) : ℝ) + (u 23 * ((-1 : ℚ) : ℝ) + u 24 * ((1 : ℚ) : ℝ))))) + 0 - 0 = 0 at c₃
  change u 0 * ((0 : ℚ) : ℝ) + (u 6 * ((0 : ℚ) : ℝ) + (u 17 * ((-1 : ℚ) : ℝ) + (u 18 * ((2 : ℚ) : ℝ) + (u 23 * ((2 : ℚ) : ℝ) + u 24 * ((-1 : ℚ) : ℝ))))) + 0 - 0 = 0 at c₄
  change u 0 * ((0 : ℚ) : ℝ) + (u 6 * ((0 : ℚ) : ℝ) + (u 17 * ((2 : ℚ) : ℝ) + (u 18 * ((-1 : ℚ) : ℝ) + (u 23 * ((2 : ℚ) : ℝ) + u 24 * ((-1 : ℚ) : ℝ))))) + p 5 - q 5 = 0 at c₅
  norm_num at c₀ c₂ c₃ c₄ c₅
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [w,c₀,c₂,c₃,c₄,c₅]


/-- Contribution of each basic certificate, minus the four possible
    costs of adding an opposing pair of constraints. -/
theorem coneScore (r d a b l h : ℝ) (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0) :
    displacedScore r d a b l h u p q =
      9*u 23 * (r + d/3) + 7*(u 18-u 17) * (r + (3*d-3*h-2*r)/7) +
      7*u 17 * (r + (3*d-8*r)/7) -
      (u 0 * (center r 0 + 10 - d) + q 0*a + p 2*b + q 5*(h+l)) := by
  obtain ⟨_,s,t,x,y,z⟩ := coneComponents hn hz
  have g : dot u (sharedRhs (10*r-5)) =
      u 0*10 + u 6*5 + u 17*4 + u 18*(10*r-5-3) - u 24*4 := by
    rw [sixRowDot hz]
    change u 0*((10:ℚ):ℝ) + (u 6*((5:ℚ):ℝ) + (u 17*((4:ℚ):ℝ) +
      (u 18*(10*r-5-3) + (u 23*((0:ℚ):ℝ) + u 24*((-4:ℚ):ℝ))))) = _
    norm_num
    ring
  have k : dot p (rightEdge r d b h) =
      p 0*(118/27-89*r/9-d) + p 2*(155/27-97*r/9+d+b) + p 5*(44*r/9-109/27+h) := by
    norm_num [dot,Fin.sum_univ_succ,rightEdge]
    rw [show center r 0 = 118/27-89*r/9 by rfl,show center r 2 = 155/27-97*r/9 by rfl,
      show center r 5 = 44*r/9-109/27 by rfl]
    change p 0*_ + (p 2*_ + p 5*_) = _
    ring
  have j : dot q (leftEdge r d a l) =
      q 0*(118/27-89*r/9-d-a) + q 2*(155/27-97*r/9+d) + q 5*(44*r/9-109/27-l) := by
    norm_num [dot,Fin.sum_univ_succ,leftEdge]
    rw [show center r 0 = 118/27-89*r/9 by rfl,show center r 2 = 155/27-97*r/9 by rfl,
      show center r 5 = 44*r/9-109/27 by rfl]
    change q 0*_ + (q 2*_ + q 5*_) = _
    ring
  rw [displacedScore,score,g,k,j,s,t,x,y,z,show center r 0 = 118/27-89*r/9 by rfl]
  ring


private theorem coneDifference (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (hs : u 17 = 0 ∨ q 5 = 0) : 0 ≤ u 18 - u 17 := by
  have f := (coneComponents hn hz).2.2.2.2.2
  rcases hs with h₀ | h₀
  · linarith only [h₀, hn.1 18]
  · linarith only [f, h₀, hn.2.1.1 5]

/-- On the restricted cone, equality of the dual score with the upper
    envelope is equivalent to seven scalar complementarity conditions.
    The first three retain precisely the maximizing pieces. The last
    four describe cancellation on zero-width intervals. -/
theorem coneOptimalIff (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (lim : d ≤ center r 0 + 10) (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (hs : u 17 = 0 ∨ q 5 = 0) :
    displacedScore r d a b l h u p q = r + excess r d h ↔
      u 23 * (excess r d h - d/3) = 0 ∧
      (u 18-u 17) * (excess r d h - (3*d-3*h-2*r)/7) = 0 ∧
      u 17 * (excess r d h - (3*d-8*r)/7) = 0 ∧
      u 0 * (center r 0 + 10 - d) = 0 ∧ q 0*a = 0 ∧ p 2*b = 0 ∧ q 5*(h+l) = 0 := by
  have bal := congrArg (fun y : ℝ => y * (r + excess r d h)) (coneComponents hn hz).1
  dsimp only at bal
  have loss := coneScore r d a b l h hn hz
  constructor
  · intro he
    have a₁ := mul_nonneg (hn.1 23) (sub_nonneg.mpr
      (show d/3 ≤ excess r d h from le_max_left _ _))
    have a₂ := mul_nonneg (coneDifference hn hz hs) (sub_nonneg.mpr
      (show (3*d-3*h-2*r)/7 ≤ excess r d h from le_trans (le_max_left _ _) (le_max_right _ _)))
    have a₃ := mul_nonneg (hn.1 17) (sub_nonneg.mpr
      (show (3*d-8*r)/7 ≤ excess r d h from le_trans (le_max_right _ _) (le_max_right _ _)))
    have a₄ := mul_nonneg (hn.1 0) (sub_nonneg.mpr lim)
    have a₅ := mul_nonneg (hn.2.2.1.1 0) ha
    have a₆ := mul_nonneg (hn.2.1.1 2) hb
    have a₇ := mul_nonneg (hn.2.2.1.1 5) (add_nonneg hh hl)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [bal,loss,he,a₁,a₂,a₃,a₄,a₅,a₆,a₇]
  · rintro ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩
    linarith only [bal,loss,a₁,a₂,a₃,a₄,a₅,a₆,a₇]

/-- Every attaining multiplier dominates a convex mixture of three explicit
    certificates. When the last piece wins strictly, its four model rows
    and both of its side rows are forced. -/
theorem coneDecomposition (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (lim : d ≤ center r 0 + 10) (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (hs : u 17 = 0 ∨ q 5 = 0)
    (he : displacedScore r d a b l h u p q = r + excess r d h) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      u 23 = α/9 ∧ u 18 = (β+γ)/7 ∧ u 17 = γ/7 ∧
      u 6 = α/9+3*β/7+γ/7 ∧ u 24 = 2*α/9+2*β/7+γ/7 ∧
      2*α/9+3*β/7+2*γ/7 ≤ p 0 ∧ α/9+γ/7 ≤ q 2 ∧ 3*β/7 ≤ p 5 ∧
      (d/3 < (3*d-8*r)/7 → (3*d-3*h-2*r)/7 < (3*d-8*r)/7 → γ=1) := by
  obtain ⟨w,s,t,x,y,z⟩ := coneComponents hn hz
  have b₀ := coneDifference hn hz hs
  refine ⟨9*u 23, 7*(u 18-u 17), 7*u 17, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hn.1 23]
  · linarith only [b₀]
  · linarith only [hn.1 17]
  · linarith only [w]
  · ring
  · ring
  · ring
  · linarith only [s]
  · linarith only [t]
  · linarith only [x,hn.2.2.1.1 0,hn.1 0]
  · linarith only [y,hn.2.1.1 2]
  · linarith only [z,hn.2.2.1.1 5]
  · intro h₁ h₂
    obtain ⟨ec,ed,_⟩ := (coneOptimalIff ha hb hl hh lim hn hz hs).mp he
    have a₃ : (3*d-8*r)/7 ≤ excess r d h :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have za := (mul_eq_zero.mp ec).resolve_right (sub_pos.mpr (h₁.trans_le a₃)).ne'
    have zb := (mul_eq_zero.mp ed).resolve_right (sub_pos.mpr (h₂.trans_le a₃)).ne'
    linarith only [w,za,zb]

end
end IntervalCertificates.Axis.DelayBox
