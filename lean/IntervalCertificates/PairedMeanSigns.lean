import IntervalCertificates.PairedMeanFrame

/- Cumulative positive counts for sign blocks. T contains every internal
   block boundary and the actual two extreme shares. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {x y : ℝ} {T : Finset ℝ}

/-- For normalized cumulative counts, h is twice the fraction of all
    positions carrying a positive sign in the prefix. -/
def Block (s t z h : ℝ) :=
  0 ≤ s ∧ s ≤ z ∧ z ≤ t ∧ t ≤ 1 ∧
    h = s^2 + min (2*(z-s)) (t^2-s^2)

theorem blockSlack {s t z E : ℝ} (h : Block s t z (E+z^2)) :
    0 ≤ E+(s-z)*(t-z) ∧ 0 ≤ E := by
  obtain ⟨hs,sz,zt,ht,eq⟩ := h
  have shape := signBlock sz zt
    (show t^2-s^2 ≤ 2*(t-s) by
      linarith only [mul_nonneg (sub_nonneg.mpr (sz.trans zt)) (show 0 ≤ 2-t-s by linarith)])
    (sub_nonneg.mpr (pow_le_pow_left₀ hs (sz.trans zt) 2)) eq rfl
  rw [add_sub_cancel_right] at shape
  exact ⟨shape,shape.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr sz) (sub_nonneg.mpr zt)))⟩

theorem signsFrame (bounds : ∀ t ∈ T, x ≤ t ∧ t ≤ y)
    (blocks : ∀ i, ∃ s t, (s ≤ x ∨ s ∈ T) ∧ (y ≤ t ∨ t ∈ T) ∧
      Block s t (p i) (e i + (p i)^2)) : Frame p e (-1) T := by
  intro a ma b mb ab gap i
  simp only [neg_neg,one_mul]
  obtain ⟨s,t,l,r,h⟩ := blocks i
  obtain ⟨ok,pos⟩ := blockSlack h
  rcases le_or_gt (p i) a with u|u
  · exact add_nonneg pos (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (u.trans ab)))
  rcases le_or_gt b (p i) with v|v
  · exact add_nonneg pos (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ab.trans v))
      (sub_nonpos.mpr v))
  apply shrinkBlock _ u.le v.le _ ok
  · rcases l with l|l
    · exact l.trans (bounds a ma).1
    exact (gap _ l).resolve_right ((h.2.1.trans_lt v).not_ge)
  rcases r with r|r
  · exact (bounds b mb).2.trans r
  exact (gap _ r).resolve_left ((u.trans_le h.2.2.1).not_ge)

def grid (K : ℕ) (c : ℝ) := (range K).image fun i : ℕ => ((i:ℝ)+1)*c

theorem gridFacts {K : ℕ} {c : ℝ} (hc : 0 < c)
    (low : x < c) (high : (K:ℝ)*c < y) :
    (grid K c).card = K ∧ ∀ t ∈ grid K c, x < t ∧ t < y := by
  constructor
  · rw [grid,card_image_of_injective,card_range]
    intro i j eq
    have e : (i:ℝ) = j := add_right_cancel (mul_right_cancel₀ hc.ne' eq)
    exact Nat.cast_injective e
  intro t mt
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mt
  have b : (i:ℝ)+1 ≤ (K:ℝ) := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (mem_range.mp mi)
  exact ⟨low.trans_le (by linarith only [mul_nonneg (Nat.cast_nonneg i) hc.le]),
    (mul_le_mul_of_nonneg_right b hc.le).trans_lt high⟩

/-- An arbitrary family filling the intervals between K tight boundary
    rows in the given sign order. Further rows and duplicate shares are
    allowed under the same block formula. The two end rows are optional
    for the count on the prescribed interval. -/
theorem allPrefixSharp {K : ℕ} {c : ℝ} (hc : 0 < c)
    (low : x < c) (high : (K:ℝ)*c < y) (xy : x < y) (top : y < 1)
    (hp : ∀ i, p i < 1)
    (blocks : ∀ i, ∃ s t, (s ≤ x ∨ s ∈ grid K c) ∧ (y ≤ t ∨ t ∈ grid K c) ∧
      Block s t (p i) (e i + (p i)^2))
    (touches : ∀ j : ℕ, j < K → ∃ i, p i = ((j:ℝ)+1)*c ∧ e i = 0)
    (aff : Bool) :
    let P := Cell p e 0 (-1) aff
    Pieces P (ratio x) (ratio y) (K/2+1) ∧
      ∀ n, Pieces P (ratio x) (ratio y) n → K/2+1 ≤ n := by
  classical
  obtain ⟨card,inside⟩ := gridFacts hc low high
  let U := insert x (insert y (grid K c))
  have mx : x ∉ grid K c := fun m => (inside _ m).1.false
  have my : y ∉ grid K c := fun m => (inside _ m).2.false
  have sub : grid K c ⊆ U := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  have size : count U.card = K/2+1 := by
    have notin : x ∉ insert y (grid K c) := by simp [mx,xy.ne]
    unfold U count
    rw [card_insert_of_notMem notin,card_insert_of_notMem my,card]
    omega
  have bounds (t) (m : t ∈ U) : x ≤ t ∧ t ≤ y := by
    simp only [U,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact ⟨le_rfl,xy.le⟩
    · exact ⟨xy.le,le_rfl⟩
    exact ⟨(inside t m).1.le,(inside t m).2.le⟩
  have cover : Frame p e (-1) U := by
    apply signsFrame bounds
    intro i
    obtain ⟨s,t,l,r,h⟩ := blocks i
    exact ⟨s,t,l.imp_right (fun h => sub h),r.imp_right (fun h => sub h),h⟩
  rw [← size]
  apply frameSharp hp (by norm_num) cover (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..)) top bounds
  intro t mt xt ty
  have m : t ∈ grid K c := (mem_insert.mp ((mem_insert.mp mt).resolve_left
    xt.ne')).resolve_left ty.ne
  obtain ⟨j,mj,rfl⟩ := mem_image.mp m
  exact touches j (mem_range.mp mj)

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
