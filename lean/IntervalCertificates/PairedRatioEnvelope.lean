import IntervalCertificates.PairedRatioTangents

/- Consecutive active tangents meet between their contacts. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section
variable {i j x l u : ℝ} {T : Finset ℝ}

theorem atContact (a : i < 2) (b : j < 2) : val (tangent j) i ≤ val (tangent i) i := by
  have p := topSquare a i
  have q := topSquare b i
  have h : 0 ≤ squareCost j i := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : squareCost i i = 0 := by simp [squareCost]
  unfold upperCost at p q
  by_contra! bad
  linarith [mul_lt_mul_of_neg_right bad (sub_neg.mpr a)]

theorem tangentSlopes (b : j < 2) (h : i ≤ j) : (tangent i).d ≤ (tangent j).d := by
  have a := h.trans_lt b
  dsimp [tangent]
  exact (div_le_div_iff₀ (pow_pos (sub_pos.mpr a) 2)
    (pow_pos (sub_pos.mpr b) 2)).mpr (by
      linarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4-i-j)])

theorem afterContact (b : j < 2) (h : i ≤ j) (r : j ≤ x) :
    val (tangent i) x ≤ val (tangent j) x := by
  have p := atContact b (h.trans_lt b)
  unfold val at *
  linarith [mul_nonneg (sub_nonneg.mpr (tangentSlopes b h)) (sub_nonneg.mpr r)]

theorem beforeContact (b : j < 2) (h : i ≤ j) (r : x ≤ i) :
    val (tangent j) x ≤ val (tangent i) x := by
  have p := atContact (h.trans_lt b) b
  unfold val at *
  linarith [mul_nonneg (sub_nonneg.mpr (tangentSlopes b h)) (sub_nonneg.mpr r)]

theorem lineMeet {p q : Line} (ord : i ≤ j) (a : val q i ≤ val p i) (b : val p j ≤ val q j) :
    ∃ x, i ≤ x ∧ x ≤ j ∧ val p x = val q x := by
  unfold val at a b ⊢
  rcases a.eq_or_lt with e|e
  · exact ⟨i,le_rfl,ord,e.symm⟩
  have pos : 0 < q.d-p.d := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg bad (sub_nonneg.mpr ord)]
  refine ⟨(p.c-q.c)/(q.d-p.d),(le_div_iff₀ pos).mpr (by linarith),
    (div_le_iff₀ pos).mpr (by linarith),?_⟩
  linarith [div_mul_cancel₀ (p.c-q.c) pos.ne']

theorem adjacent (valid : GoodKnots T) (first : i ∈ T) (last : j ∈ T)
    (o : i ≤ j) (between : ∀ t ∈ T, t ≤ i ∨ j ≤ t) :
    ∃ x, i ≤ x ∧ x ≤ j ∧ Dominates T i x ∧ Dominates T j x := by
  have a : i < 2 := by linarith [(valid i first).2]
  have b : j < 2 := by linarith [(valid j last).2]
  obtain ⟨r,lo,hi,e⟩ := lineMeet o (atContact a b) (atContact b a)
  have dom : Dominates T i r := by
    intro k m
    rcases between k m with h|h
    · exact afterContact a h lo
    rw [e]
    exact beforeContact (by linarith [(valid k m).2]) h hi
  exact ⟨r,lo,hi,dom,fun k m => (dom k m).trans e.le⟩

theorem fractionalPiece (valid : GoodKnots T) (a : 1 ≤ l) (ord : l ≤ u) (h : u < 2)
    (side : ∀ i ∈ T, i ≤ l ∨ u ≤ i) : FullCell T false l u := by
  let D : Line := ⟨2,-1⟩
  have e (x : ℝ) : val D x = 2-x := by dsimp [D,val]; ring
  refine ⟨D,unitLine,by simp,by rw [e]; linarith,by rw [e]; linarith,
    ⟨0,0,0,by simp [Bern,quad,middle],fun r => ?_⟩,?_,
    shiftProduct _ a (a.trans ord) (by simp [unitLine,val]) (by simp [unitLine,val])⟩
  · dsimp [quad,upperCost,D,val,unitLine]; ring
  intro t m
  have eq : lowerCost D unitLine t = squareCost t := by
    funext r
    unfold lowerCost squareCost
    rw [e]
    dsimp [unitLine,val]
    have nz : (2-t)^2 ≠ 0 := (pow_pos (sub_pos.mpr (show t < 2 from by linarith [(valid t m).2])) 2).ne'
    apply (eq_div_iff nz).mpr
    rw [add_mul,mul_assoc (2-r),div_mul_cancel₀ _ nz]
    ring
  rw [eq]
  exact checkedSquare ord (side t m)

end
end IntervalCertificates.Acoustic.Paired.Ratio
