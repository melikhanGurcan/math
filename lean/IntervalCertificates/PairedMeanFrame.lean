import IntervalCertificates.PairedMeanSharp

/- A smaller list of shares can certify all rows. In particular the list
   may consist of the abscissae of the lower convex hull vertices. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {g k x y a b : ℝ} {aff : Bool} {T : Finset ℝ}

def BetweenMarks (T : Finset ℝ) (a b : ℝ) :=
  ∀ t ∈ T, t ≤ a ∨ b ≤ t

def Frame (p e : ι → ℝ) (k : ℝ) (T : Finset ℝ) :=
  ∀ a ∈ T, ∀ b ∈ T, a ≤ b → BetweenMarks T a b →
    ∀ i, 0 ≤ e i + (-k)*(a-p i)*(b-p i)

/-- Chords are tested only at rows between their endpoints. The endpoint
    heights E and F are slacks measured above the target parabola. -/
theorem chordFrame (hk : k ≤ 0) (he : ∀ i, 0 ≤ e i)
    (chords : ∀ a ∈ T, ∀ b ∈ T, a < b → BetweenMarks T a b →
      ∀ i, a < p i → p i < b →
        ∃ E F : ℝ, 0 ≤ E ∧ 0 ≤ F ∧
          (b-p i)*(E-k*a^2) + (p i-a)*(F-k*b^2) ≤ (b-a)*(e i-k*(p i)^2)) :
    Frame p e k T := by
  intro a ma b mb ab gap i
  rcases le_or_gt (p i) a with l|l
  · rw [mul_assoc]
    exact add_nonneg (he i) (mul_nonneg (neg_nonneg.mpr hk)
      (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (l.trans ab))))
  rcases le_or_gt b (p i) with r|r
  · rw [mul_assoc]
    exact add_nonneg (he i) (mul_nonneg (neg_nonneg.mpr hk)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ab.trans r)) (sub_nonpos.mpr r)))
  obtain ⟨E,F,hE,hF,line⟩ := chords a ma b mb (l.trans r) gap i l r
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (l.trans r))
  linarith only [line,mul_nonneg (sub_nonneg.mpr r.le) hE,
    mul_nonneg (sub_nonneg.mpr l.le) hF]

theorem frameUpper (h : Frame p e k T) (hx : x ∈ T) (hy : y ∈ T)
    (top : y < 1) (bounds : ∀ t ∈ T, x ≤ t ∧ t ≤ y) :
    Pieces (Cell p e g k aff) (ratio x) (ratio y) (count T.card) := by
  refine suffixCover _ T ?_ T (Subset.refl _) x hx hy bounds (fun _ mt => .inr mt)
  intro a t b ma mt mb at' tb gap
  have ha := (bounds a ma).2.trans_lt top
  have hb := (bounds b mb).2.trans_lt top
  refine .leaf ((ratioOrder ha hb).mpr (at'.trans tb)) (bridgeCell (a := t) ha hb ?_ ?_)
  · apply h a ma t mt at'
    intro z mz
    rcases gap z mz with r|r|r
    · exact .inl r
    · exact .inr r.ge
    exact .inr (tb.trans r)
  have right := h t mt b mb tb (by
    intro z mz
    rcases gap z mz with r|r|r
    · exact .inl (r.trans at')
    · exact .inl r.le
    exact .inr r)
  intro i
  rw [mul_right_comm]
  exact right i

theorem frameSharp (hp : ∀ i, p i < 1) (hk : k ≠ 0) (h : Frame p e k T)
    (hx : x ∈ T) (hy : y ∈ T) (top : y < 1)
    (bounds : ∀ t ∈ T, x ≤ t ∧ t ≤ y)
    (tight : ∀ t ∈ T, x < t → t < y → ∃ i, p i = t ∧ e i = 0)
    (g : ℝ) (aff : Bool) :
    let P := Cell p e g k aff
    Pieces P (ratio x) (ratio y) (count T.card) ∧
      ∀ n, Pieces P (ratio x) (ratio y) n → count T.card ≤ n := by
  classical
  refine ⟨frameUpper h hx hy top bounds,fun n cert => ?_⟩
  obtain ⟨S,c,hs⟩ := interiorCount hp hk cert
  have low := (bounds x hx).2.trans_lt top
  have sub : T ⊆ insert x (insert y S) := by
    intro t mt
    rcases (bounds t mt).1.eq_or_lt with l|l
    · exact mem_insert.mpr (.inl l.symm)
    apply mem_insert_of_mem
    rcases (bounds t mt).2.eq_or_lt with r|r
    · exact mem_insert.mpr (.inl r)
    obtain ⟨i,rfl,ei⟩ := tight t mt l r
    apply mem_insert_of_mem
    exact hs i ⟨ei,lt_of_not_ge (fun z => l.not_ge ((ratioOrder (hp i) low).mp z)),
      lt_of_not_ge (fun z => r.not_ge ((ratioOrder top (hp i)).mp z))⟩
  have := card_le_card sub
  have := card_insert_le x (insert y S)
  have := card_insert_le y S
  have := atLeastOne cert
  unfold count
  omega

/-- On a block with all positive signs before the negative signs, the
    cumulative positive count is above the chord of its endpoint counts.
    Variables here are already divided by the full record length. -/
theorem signBlock {s t z h B : ℝ} (h1 : s ≤ z) (h2 : z ≤ t)
    (h3 : B ≤ 2*(t-s)) (h4 : 0 ≤ B)
    (shape : h = s^2 + min (2*(z-s)) B) (inc : B = t^2-s^2) :
    0 ≤ h-z^2+(s-z)*(t-z) := by
  rw [shape]
  rcases le_total (2*(z-s)) B with l|l
  · rw [min_eq_left l]
    rcases h1.eq_or_lt with u|u
    · rw [← u]; linarith
    have hst : s < t := u.trans_le h2
    have bound : 0 ≤ 2-t-s := by
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hst)
      linarith
    linarith only [mul_nonneg (sub_nonneg.mpr h1) bound]
  rw [min_eq_right l,inc]
  rcases h1.eq_or_lt with u|u
  · rw [← u]; linarith
  have hst : s < t := u.trans_le h2
  have bound : 0 ≤ t+s := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hst)
    linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h2) bound]

theorem shrinkBlock {s t z E : ℝ} (sa : s ≤ a) (az : a ≤ z)
    (zb : z ≤ b) (bt : b ≤ t) (h : 0 ≤ E+(s-z)*(t-z)) :
    0 ≤ E+(a-z)*(b-z) := by
  have d := mul_le_mul_of_nonneg_right (sub_le_sub_right sa z) (sub_nonneg.mpr zb)
  have q := mul_le_mul_of_nonpos_left (sub_le_sub_right bt z) (sub_nonpos.mpr (sa.trans az))
  linarith only [d,q,h]

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
