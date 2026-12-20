import IntervalCertificates.PairedSign
import Mathlib.Tactic.NormNum

/- Lower bounds on a difference of means from ratio intervals.
   Counts are real except where their integrality strengthens the bound. -/
namespace IntervalCertificates.Acoustic.Paired.Slice

/-- A linear form on unfiltered schedules, with a separate centre for each mean. -/
noncomputable def cost (n m v w a b r : ℝ) : ℝ :=
  v-a*n+r*(b*m-w)

theorem common (n m v w a r : ℝ) :
    cost n m v w a a r = SignTest.line n m v w a r := rfl

theorem atCounts {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (v w a b : ℝ) :
    cost n m v w a b (n/m) = n*(v/n-w/m-(a-b)) := by
  have f : n/m*m = n := div_mul_cancel₀ _ hm.ne'
  calc
    _ = SignTest.line n m v w a (n/m) + (b-a)*(n/m*m) := by
      unfold cost SignTest.line
      ring
    _ = _ := by rw [SignTest.atRatio hn hm, f]; ring

/-- Chords of the lower envelope lie below each individual cost. -/
theorem chord {n m v w a b L U x y r t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hr : r = (1-t)*L+t*U)
    (left : x ≤ cost n m v w a b L) (right : y ≤ cost n m v w a b U) :
    (1-t)*x+t*y ≤ cost n m v w a b r := by
  refine (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left right ht)).trans ?_
  rw [hr]
  unfold cost
  exact le_of_eq (by ring)

/-- No sign assumption is needed. Equal anchors are permitted. -/
theorem bound {n m v w a b L U x y t : ℝ} (hn : 0 < n) (hm : 0 < m)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hr : n/m = (1-t)*L+t*U)
    (left : x ≤ cost n m v w a b L) (right : y ≤ cost n m v w a b U) :
    a-b+((1-t)*x+t*y)/n ≤ v/n-w/m := by
  have h := chord ht hu hr left right
  rw [atCounts hn hm, mul_comm n] at h
  linarith [(div_le_iff₀ hn).mpr h]

/-- Refining a chord by endpoint bounds above the old affine function
    retains that function at every interpolated ratio. -/
theorem refineChord {L U r x y c d t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hr : r = (1-t)*L+t*U)
    (left : c+L*d ≤ x) (right : c+U*d ≤ y) :
    c+r*d ≤ (1-t)*x+t*y := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left right ht))
  rw [hr]
  exact le_of_eq (by ring)

/-- A common positive endpoint bound divided by an upper count is retained. -/
theorem previous {n B x y δ t : ℝ} (hn : 0 < n) (hb : n ≤ B)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hd : 0 ≤ δ)
    (left : δ ≤ x) (right : δ ≤ y) :
    δ/B ≤ ((1-t)*x+t*y)/n := by
  have h : δ ≤ (1-t)*x+t*y := by
    simpa using (refineChord (L := 0) (U := 0) (r := 0) (c := δ) (d := 0)
      ht hu (by ring) (by simpa using left : δ+0*0 ≤ x)
      (by simpa using right : δ+0*0 ≤ y))
  exact (div_le_div_iff₀ (hn.trans_le hb) hn).mpr
    ((mul_le_mul_of_nonneg_left hb hd).trans (mul_le_mul_of_nonneg_right h (hn.le.trans hb)))

variable {ι : Type*}

/-- Each retained count pair may select its own centres and interval.
    Both endpoint inequalities are checked on the entire schedule family. -/
theorem cover (n m v w : ι → ℝ) (K : ℝ → ℝ → Prop) (δ : ℝ)
    (counts : ∀ i, 0 < n i ∧ 0 < m i ∧ K (n i) (m i))
    (proofs : ∀ N M, K N M → ∃ a b L U x y t : ℝ,
      0 ≤ t ∧ t ≤ 1 ∧ N/M = (1-t)*L+t*U ∧
      (∀ i, x ≤ cost (n i) (m i) (v i) (w i) a b L) ∧
      (∀ i, y ≤ cost (n i) (m i) (v i) (w i) a b U) ∧
      δ ≤ a-b+((1-t)*x+t*y)/N) :
    ∀ i, δ ≤ v i/n i-w i/m i := by
  intro i
  obtain ⟨hn, hm, mem⟩ := counts i
  obtain ⟨a,b,L,U,x,y,t,ht,hu,hr,left,right,lo⟩ := proofs _ _ mem
  exact lo.trans (bound hn hm ht hu hr (left i) (right i))

/-- For a total cap of 2k+1 the sharp reciprocal bound follows if
    the smaller of the two counts is at most k. -/
theorem smaller {n m k : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hnk : n ≤ k) (cap : n+m ≤ 2*k+1) :
    (2*k+1)*n*m ≤ k*(k+1)*(n+m) := by
  rcases le_total ((2*k+1)*n) (k*(k+1)) with h | h
  · have a := mul_le_mul_of_nonneg_right h hm
    have b := mul_nonneg (mul_nonneg hk (by linarith : 0 ≤ k+1)) hn
    linarith
  have a := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr cap)
  have b := mul_nonneg (by linarith : 0 ≤ 2*k+1)
    (mul_nonneg (sub_nonneg.mpr hnk) (by linarith : 0 ≤ k+1-n))
  linarith

theorem oddCap (n m k : ℕ) (cap : n+m ≤ 2*k+1) :
    (2*(k:ℝ)+1)*n*m ≤ (k:ℝ)*(k+1)*(n+m) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have total : (n:ℝ)+m ≤ 2*k+1 := by exact_mod_cast cap
  rcases (by omega : n ≤ k ∨ m ≤ k) with h | h
  · exact smaller hn hm hk (by exact_mod_cast h) total
  have f := smaller hm hn hk (by exact_mod_cast h) (by linarith)
  linarith

theorem oddSharp (k : ℝ) :
    (2*k+1)*k*(k+1) = k*(k+1)*(k+(k+1)) := by ring

/-- Exact recovery of the lower bound in the twenty-position example. -/
theorem oneSeventh (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (cap : n+m ≤ 15) :
    (1:ℝ)/7 ≤ (8-n)/(n:ℝ)-((m:ℝ)-8)/m := by
  have x : 0 < (n:ℝ) := by exact_mod_cast hn
  have y : 0 < (m:ℝ) := by exact_mod_cast hm
  have h := oddCap n m 7 cap
  norm_num at h
  rw [le_sub_iff_add_le, le_div_iff₀ x, add_mul, div_mul_eq_mul_div,
      add_comm, ← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ y]
  linarith

theorem attained : (8-(7:ℝ))/7-((8:ℝ)-8)/8 = 1/7 := by norm_num

/-- Two fixed schedules suffice to place a ceiling on all choices of
    centres at any count pair in their convex span. -/
theorem mixedCost {n₁ m₁ v₁ w₁ n₂ m₂ v₂ w₂ a b r x q : ℝ}
    (hq : 0 ≤ q) (hk : q ≤ 1)
    (first : x ≤ cost n₁ m₁ v₁ w₁ a b r)
    (last : x ≤ cost n₂ m₂ v₂ w₂ a b r) :
    x ≤ cost ((1-q)*n₁+q*n₂) ((1-q)*m₁+q*m₂)
      ((1-q)*v₁+q*v₂) ((1-q)*w₁+q*w₂) a b r := by
  have h := add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hk))
    (mul_le_mul_of_nonneg_left last hq)
  calc
    x = (1-q)*x+q*x := by ring
    _ ≤ _ := h
    _ = _ := by unfold cost; ring

theorem mixtureBarrier {n₁ m₁ v₁ w₁ n₂ m₂ v₂ w₂ a b L U x y t q : ℝ}
    (hq : 0 ≤ q) (hk : q ≤ 1)
    (hn : 0 < (1-q)*n₁+q*n₂) (hm : 0 < (1-q)*m₁+q*m₂)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hr : ((1-q)*n₁+q*n₂)/((1-q)*m₁+q*m₂) = (1-t)*L+t*U)
    (lx : x ≤ cost n₁ m₁ v₁ w₁ a b L) (ly : x ≤ cost n₂ m₂ v₂ w₂ a b L)
    (ux : y ≤ cost n₁ m₁ v₁ w₁ a b U) (uy : y ≤ cost n₂ m₂ v₂ w₂ a b U) :
    a-b+((1-t)*x+t*y)/((1-q)*n₁+q*n₂) ≤
      ((1-q)*v₁+q*v₂)/((1-q)*n₁+q*n₂)-((1-q)*w₁+q*w₂)/((1-q)*m₁+q*m₂) :=
  bound hn hm ht hu hr (mixedCost hq hk lx ly) (mixedCost hq hk ux uy)

/-- Separate centres −1 and 1 remove all dependence on the selected
    schedule in the twenty-position example. -/
theorem cancelled (n m r : ℝ) :
    cost n m (8-n) (m-8) (-1) 1 r = 8+8*r := by unfold cost; ring

theorem continuousGap :
    (8-(15:ℝ)/2)/(15/2)-(15/2-8)/(15/2) = 2/15 ∧ (2:ℝ)/15 < 1/7 := by
  norm_num

/-- Two schedules have the same average count pair as a third.
    Every linear bound valid on both is valid on their midpoint. -/
theorem obstruction {a b L U x y t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hr : 1 = (1-t)*L+t*U)
    (lx : x ≤ cost 2 6 2 4 a b L) (ly : x ≤ cost 6 2 (-4) (-2) a b L)
    (ux : y ≤ cost 2 6 2 4 a b U) (uy : y ≤ cost 6 2 (-4) (-2) a b U) :
    a-b+((1-t)*x+t*y)/4 ≤ -(1:ℝ)/2 := by
  have l := chord ht hu hr lx ux
  have r := chord ht hu hr ly uy
  unfold cost at l r
  linarith

theorem positiveRows :
    (2:ℝ)/2-4/6 = 1/3 ∧ (-4:ℝ)/6-(-2)/2 = 1/3 ∧ (4:ℝ)/4-(-4)/4 = 2 := by
  norm_num

end IntervalCertificates.Acoustic.Paired.Slice
