import IntervalCertificates.WitnessCells
import IntervalCertificates.AllSupports

namespace IntervalCertificates.Pentagons
noncomputable section

variable {m : ℕ} {i : Fin m} {x y : ℝ}

private theorem sepFlip (h : SameSupports (singleSlope i x) (singleSlope i y)) :
    SameSupports (singleSlope i y) (singleSlope i x) := fun S => (h S).symm

/- Detect the upper unbounded interval by the full support family at slope two. -/
private theorem sepAbove (h : SameSupports (singleSlope i x) (singleSlope i y))
    (hx : 1 < x) : 1 < y := by
  have ht : ∀ j, 1 < singleSlope i x j := by
    intro j
    unfold singleSlope
    split
    · exact hx
    · norm_num
  have hs := (exactStability (singleSlope i x)).mpr ht
  have hy := (exactStability (singleSlope i y)).mp (fun S => (h S).symm.trans (hs S)) i
  simpa [singleSlope] using hy

/- Reproduce a test support, retaining both positive and vanishing coordinates. -/
private theorem sepCopy (h : SameSupports (singleSlope i x) (singleSlope i y))
    {u : Weights m} (hu : NormalAt (singleSlope i x) u) :
    ∃ v, NormalAt (singleSlope i y) v ∧ (∀ r, 0 < u r ↔ 0 < v r) ∧
      ∀ r, u r = 0 → v r = 0 := by
  obtain ⟨v, hv, he⟩ := (h (rows u)).mp ⟨u, hu, rfl⟩
  have hp : ∀ r, 0 < u r ↔ 0 < v r := by
    intro r
    have hr : r ∈ rows u ↔ r ∈ rows v := by rw [he]
    simpa [rows] using hr
  refine ⟨v, hv, hp, ?_⟩
  intro r hr
  exact le_antisymm (le_of_not_gt fun e => hr.not_gt ((hp r).mpr e)) (hv.1 r)

private theorem sepRead {a b e : ℝ} (ha : 0 ≤ a) (he : 0 < e)
    (h : 2*a = b*e) : 0 ≤ b ∧ (0 < a ↔ 0 < b) := by
  constructor
  · by_contra! hn
    linarith only [ha, h, mul_neg_of_neg_of_pos hn he]
  · refine Iff.trans ?_ (mul_pos_iff_of_pos_right he)
    rw [← h]
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).symm

private theorem sepOuter (law : OuterWitnessLaw)
    (h : SameSupports (singleSlope i x) (singleSlope i y)) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    -1 ≤ y ∧ y ≤ 1 ∧ (-1 < x ↔ -1 < y) ∧ (x < 1 ↔ y < 1) := by
  obtain ⟨u, hu, ha, hb, he, hc, hd⟩ := law i hx hx'
  obtain ⟨v, hv, hp, hz⟩ := sepCopy h hu
  obtain ⟨h₁, h₂⟩ := hv.2.1 i
  rw [hz _ ha] at h₁
  rw [hz _ hb] at h₁ h₂
  simp only [singleSlope, if_true] at h₂
  have he' := (hp _).mp he
  obtain ⟨hl, hl'⟩ := sepRead (b := y+1) (hv.1 (A i.succ)) he' (by linarith only [h₁, h₂])
  obtain ⟨hr, hr'⟩ := sepRead (b := 1-y) (hv.1 (B i.succ)) he' (by linarith only [h₁, h₂])
  refine ⟨by linarith only [hl], by linarith only [hr], ?_, ?_⟩
  · exact hc.symm.trans ((hp _).trans (hl'.trans (by constructor <;> intro <;> linarith)))
  · exact hd.symm.trans ((hp _).trans (hr'.trans sub_pos))

private theorem sepInner (law : InnerWitnessLaw) (hi : i.val + 1 < m)
    (h : SameSupports (singleSlope i x) (singleSlope i y)) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ y ∧ (0 < x ↔ 0 < y) := by
  obtain ⟨u, hu, _, hb, he, hf, hg⟩ := law i hi hx hx'
  obtain ⟨v, hv, hp, hz⟩ := sepCopy h hu
  obtain ⟨_, h₂⟩ := hv.2.1 i
  rw [hz _ hb] at h₂
  simp only [singleSlope, if_true] at h₂
  let j : Fin m := ⟨i.val+1,hi⟩
  obtain ⟨h₃, h₄⟩ := hv.2.1 j
  have hji : j.castSucc = i.succ := rfl
  rw [hji, hz _ hf] at h₃ h₄
  rw [mul_zero] at h₄
  obtain ⟨hl, hr⟩ := sepRead (b := y) (hv.1 (A j.succ)) ((hp _).mp he)
    (by linarith only [h₂, h₃, h₄])
  exact ⟨hl, hg.symm.trans ((hp _).trans hr)⟩

private theorem sepBelow {k : ℝ} (hk : k < 1)
    (h : SameSupports (singleSlope i x) (singleSlope i y))
    (test : k ≤ x → x ≤ 1 → k ≤ y ∧ (k < x ↔ k < y)) :
    k ≤ x → k ≤ y ∧ (k < x ↔ k < y) := by
  intro hx
  rcases le_or_gt x 1 with hb | hb
  · exact test hx hb
  · have hy := hk.trans (sepAbove h hb)
    exact ⟨hy.le, iff_of_true (hk.trans hb) hy⟩

private theorem sepSides {k : ℝ}
    (h : k ≤ x → k ≤ y ∧ (k < x ↔ k < y))
    (g : k ≤ y → k ≤ x ∧ (k < y ↔ k < x)) : SameSide k x y := by
  have he : k ≤ x ↔ k ≤ y := ⟨fun hx => (h hx).1, fun hy => (g hy).1⟩
  exact ⟨by simpa only [not_le] using he.not,
    fun hx => (h hx.le).2.mp hx, fun hy => (g hy.le).2.mp hy⟩

private theorem sepLessOne (law : OuterWitnessLaw)
    (h : SameSupports (singleSlope i x) (singleSlope i y))
    (hm : SameSide (-1) x y) (hx : x < 1) : y < 1 := by
  rcases lt_or_ge x (-1) with ha | ha
  · exact ((hm.1.mp ha).trans (by norm_num))
  · exact (sepOuter law h ha hx.le).2.2.2.mp hx

/-- For a single varied slope, agreement of all supports forces agreement
at each outer cut, and at zero whenever the next block exists. -/
theorem cellNecessary
    (h : SameSupports (singleSlope i x) (singleSlope i y)) : SameCell (i.val+1<m) x y := by
  have hm : SameSide (-1) x y := by
    apply sepSides
    · apply sepBelow (by norm_num) h
      intro ha hb
      obtain ⟨he, _, hf, _⟩ := sepOuter outerWitness h ha hb
      exact ⟨he, hf⟩
    · apply sepBelow (by norm_num) (sepFlip h)
      intro ha hb
      obtain ⟨he, _, hf, _⟩ := sepOuter outerWitness (sepFlip h) ha hb
      exact ⟨he, hf⟩
  refine ⟨hm, ⟨⟨sepLessOne outerWitness h hm, sepLessOne outerWitness (sepFlip h) (sideSymm hm)⟩,
    ⟨sepAbove h, sepAbove (sepFlip h)⟩⟩, fun hi => ?_⟩
  exact sepSides (sepBelow zero_lt_one h (sepInner innerWitness hi h))
    (sepBelow zero_lt_one (sepFlip h) (sepInner innerWitness hi (sepFlip h)))

end
end IntervalCertificates.Pentagons
