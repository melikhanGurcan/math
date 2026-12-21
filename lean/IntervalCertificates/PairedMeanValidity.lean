import IntervalCertificates.PairedMeanPositive

/- Validity tests in the normalized variables, equivalent to a lower
   bound on all mixtures of the original rows. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {g k : ℝ}

theorem hullIffValid [Fintype ι] {n m v w S : ι → ℝ} {b t : ℝ}
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) (pos : ∀ i, 0 < S i)
    (nEq : ∀ i, n i = S i*p i) (mEq : ∀ i, m i = S i*(1-p i))
    (ht : ∀ i, v i+w i = S i*(g+b*p i))
    (he : ∀ i, v i = S i*(e i+(g+t)*p i-(t-b)*(p i)^2)) :
    Hull n m v w t ↔ Valid p e g (t-b) := by
  rw [← hullCriterion hn hm,pairCriterion hn hm]
  refine ⟨fun h => ofCentres h pos nEq mEq ht he,fun h r => ?_⟩
  rcases lt_or_ge 0 r with a|a
  · obtain ⟨z,hz⟩ := h r a
    refine ⟨z,fun i => ?_⟩
    rw [normalize _ _ _ _ _ _ _ _ _ _ _ _ (nEq i) (mEq i) (ht i) (he i)]
    exact mul_nonneg (pos i).le (hz i)
  have neg (i) : slope (n i) (m i) r < 0 :=
    sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg a (hm i).le).trans_lt (hn i))
  exact intervals (fun i => gap (n i) (v i) (w i) t r) (fun i => slope (n i) (m i) r)
    (fun i eq => ((neg i).ne eq).elim) (fun i _ hi _ => ((neg i).not_gt hi).elim)

theorem validNonpos (hp : ∀ i, 0 < p i ∧ p i < 1) (hk : k ≤ 0) :
    Valid p e g k ↔ ∀ i, 0 ≤ e i := by
  refine ⟨fun h => ownSlack hp h,fun he r hr => ?_⟩
  have pos : 0 < 1+r := by linarith
  let z := g-k*(r/(1+r))
  refine ⟨z,fun i => ?_⟩
  have eq : (1+r)*(z-g+k*p i) = -k*dev (p i) r := by
    unfold z dev
    rw [add_mul,one_mul]
    have u := mul_div_cancel₀ r pos.ne'
    linarith only [congrArg (fun t : ℝ => k*t) u]
  apply nonneg_of_mul_nonneg_right _ pos
  rw [cost,mul_add,mul_left_comm (1+r) (dev _ _),eq]
  apply add_nonneg (mul_nonneg pos.le (mul_nonneg pos.le (he i)))
  rw [← mul_assoc,mul_comm (dev _ _) (-k),mul_assoc,← sq]
  exact mul_nonneg (neg_nonneg.mpr hk) (sq_nonneg _)

theorem validPositive [Fintype ι] [Nonempty ι]
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hk : 0 < k) :
    Valid p e g k ↔ ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (∀ i, 0 ≤ err k (p i) (e i) a) ∧
      ∃ i j, a = pairPoint k (p i) (p j) (e i) (e j) := by
  refine ⟨fun h => common hp h hk,?_⟩
  rintro ⟨a,_,_,ha,_⟩ r hr
  refine ⟨val (rule g k a) r,fun i => ?_⟩
  rw [← unitCost,squareForm]
  exact add_nonneg (mul_nonneg (by linarith) (ha i))
    (mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr (hp i).2.le)) (sq_nonneg _))

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
