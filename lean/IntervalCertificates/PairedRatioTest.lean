import IntervalCertificates.PairedRatio

/- An exact test for violations of a lower bound along an entire segment. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
noncomputable section

def quad (A B C t : ℝ) : ℝ := A*t^2 + B*t + C

def violation (A B C : ℝ) : Prop :=
  0 < A ∧ -2*A < B ∧ B < 0 ∧ 4*A*C < B^2

/-- The witness is rational for rational coefficients. -/
theorem vertex {A B C : ℝ} (h : violation A B C) :
    0 < -B/(2*A) ∧ -B/(2*A) < 1 ∧ quad A B C (-B/(2*A)) < 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have pos : 0 < 2*A := by linarith
  refine ⟨div_pos (neg_pos.mpr hc) pos,(div_lt_one pos).mpr (by linarith),?_⟩
  set t := -B/(2*A)
  have e : t*(2*A) = -B := div_mul_cancel₀ _ pos.ne'
  have v : 4*A*quad A B C t = (2*A*t+B)^2 + 4*A*C - B^2 := by unfold quad; ring
  rw [show 2*A*t+B = 0 by linarith,zero_pow (by decide : 2 ≠ 0), zero_add] at v
  exact neg_of_mul_neg_right (v.trans_lt (sub_neg.mpr hd)) (by linarith)

theorem violationTest {A B C : ℝ} (left : 0 ≤ C) (right : 0 ≤ A+B+C) :
    (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ quad A B C t < 0) ↔ violation A B C := by
  constructor
  · rintro ⟨t,ht,hu,h⟩
    unfold quad at h
    have e := sub_nonneg.mpr hu
    have ha : 0 < A := by
      by_contra! bad
      linarith [mul_nonneg ht right,mul_nonneg e left,
        mul_nonpos_of_nonpos_of_nonneg bad (mul_nonneg ht e)]
    have hb : -2*A < B := by
      by_contra! bad
      linarith [mul_nonneg ha.le (sq_nonneg (1-t)),mul_nonneg (sub_nonneg.mpr bad) e]
    have hc : B < 0 := by
      by_contra! bad
      linarith [mul_nonneg ha.le (sq_nonneg t),mul_nonneg bad ht]
    refine ⟨ha,hb,hc,?_⟩
    linarith [mul_neg_of_pos_of_neg ha h,sq_nonneg (2*A*t+B)]
  intro h
  obtain ⟨ht,hu,hq⟩ := vertex h
  exact ⟨_,ht.le,hu.le,hq⟩

def residual (n m v w τ : ℝ) : ℝ := m*v-n*w-τ*n*m

theorem residualMeaning {n m : ℝ} (v w τ : ℝ) (hn : 0 < n) (hm : 0 < m) :
    τ ≤ v/n-w/m ↔ 0 ≤ residual n m v w τ := by
  have e : residual n m v w τ = n*m*(v/n-w/m-τ) := by
    have a : n*(v/n) = v := mul_div_cancel₀ _ hn.ne'
    have b : m*(w/m) = w := mul_div_cancel₀ _ hm.ne'
    unfold residual
    rw [mul_sub,mul_sub,mul_assoc n m (w/m),b,mul_comm n m,
      mul_assoc m n (v/n),a]
    ring
  rw [e]
  exact ⟨fun h => mul_nonneg (mul_pos hn hm).le (sub_nonneg.mpr h),
    fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h (mul_pos hn hm))⟩

/-- Express the quadratic along a segment using only three residuals. -/
theorem segmentIdentity (n m v w N M V W τ t : ℝ) :
    let A := residual (N-n) (M-m) (V-v) (W-w) τ
    let C := residual n m v w τ
    let B := residual N M V W τ - C - A
    residual (mix n N t) (mix m M t) (mix v V t) (mix w W t) τ = quad A B C t := by
  dsimp [residual,mix,quad]
  ring

theorem segmentTest {n m v w N M V W τ : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hN : 0 < N) (hM : 0 < M)
    (left : τ ≤ v/n-w/m) (right : τ ≤ V/N-W/M) :
    let A := residual (N-n) (M-m) (V-v) (W-w) τ
    let C := residual n m v w τ
    let B := residual N M V W τ - C - A
    (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mix v V t / mix n N t - mix w W t / mix m M t < τ) ↔
      violation A B C := by
  intro A C B
  have a : 0 ≤ C := (residualMeaning _ _ _ hn hm).mp left
  have b : 0 ≤ A+B+C := by
    unfold B
    linarith [(residualMeaning _ _ _ hN hM).mp right]
  rw [← violationTest a b]
  have key (t) (ht : 0 ≤ t) (hu : t ≤ 1) :
      mix v V t / mix n N t - mix w W t / mix m M t < τ ↔ quad A B C t < 0 := by
    rw [← not_le, residualMeaning _ _ _ (mixPos hn hN ht hu) (mixPos hm hM ht hu),
      segmentIdentity,not_le]
  exact ⟨by rintro ⟨t,ht,hu,h⟩; exact ⟨_,ht,hu,(key t ht hu).mp h⟩,
    by rintro ⟨t,ht,hu,h⟩; exact ⟨_,ht,hu,(key t ht hu).mpr h⟩⟩

end
end IntervalCertificates.Acoustic.Paired.Ratio
