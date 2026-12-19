import IntervalCertificates.SharedKnots

/-! Propagation of exact minimum support from one interior point of a
chord, then all five open cells of the synthetic shared-delay example. -/
namespace IntervalCertificates
open Finset
open scoped Classical
noncomputable section

/-- A normalized cancellation is optimal at a strict convex combination at
the chord level exactly when it certifies both endpoints. -/
theorem chordDualIff {I J : Type} [Fintype I] [Fintype J]
    {M : I → J → ℝ} {b c w : I → ℝ} {p q t : ℝ} {x y : J → ℝ}
    (hx : Feasible M b w p x) (hy : Feasible M c w q y)
    (ht : 0 < t) (ht' : t < 1) (u : I → ℝ) :
    matchingDual M (mix t b c) w ((1-t)*p+t*q) u ↔
      matchingDual M b w p u ∧ matchingDual M c w q u := by
  constructor
  · rintro ⟨hu,hn,hv⟩
    rw [dotMix] at hv
    have hp := lowerBound hu hn hx
    have hq := lowerBound hu hn hy
    have p' : -dot u b = p := by
      apply hp.eq_of_not_lt
      intro h
      have h1 := mul_lt_mul_of_pos_left h (sub_pos.mpr ht')
      have h2 := mul_le_mul_of_nonneg_left hq ht.le
      linarith only [h1,h2,hv]
    have q' : -dot u c = q := by
      apply hq.eq_of_not_lt
      intro h
      have h1 := mul_lt_mul_of_pos_left h ht
      have h2 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'.le)
      linarith only [h1,h2,hv]
    exact ⟨⟨hu,hn,p'⟩,⟨hu,hn,q'⟩⟩
  · rintro ⟨⟨hu,hn,hp⟩,_,_,hq⟩
    refine ⟨hu,hn,?_⟩
    rw [dotMix,← hp,← hq]
    ring

/-- Stronger than interpolation of the objective: the minimum cardinality
also propagates from any one strictly interior sample at chord height. -/
theorem chordSize {I J : Type} [Fintype I] [Fintype J]
    {M : I → J → ℝ} {b c w : I → ℝ} {p q a t : ℝ} {x y : J → ℝ} {k : ℕ}
    (hx : Feasible M b w p x) (hy : Feasible M c w q y)
    (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (ht' : t < 1)
    (known : exactSize M (mix a b c) w ((1-a)*p+a*q) k) :
    exactSize M (mix t b c) w ((1-t)*p+t*q) k := by
  obtain ⟨_,⟨u,hu,sz⟩,lo⟩ := known
  have joint := (chordDualIff hx hy ha ha' u).mp hu
  refine ⟨⟨mix t x y,profileOptimal ht.le ht'.le hx hy
    joint.1.1 joint.1.2.1 joint.1.2.2 joint.2.2.2⟩,⟨u,?_,sz⟩,?_⟩
  · exact (chordDualIff hx hy ht ht' u).mpr joint
  intro v hv
  exact lo v ((chordDualIff hx hy ha ha' v).mpr ((chordDualIff hx hy ht ht' v).mp hv))

theorem chordParameters {a b t : ℝ} (h : a < t) (g : t < b) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ (1-z)*a+z*b = t := by
  have pos := sub_pos.mpr (lt_trans h g)
  refine ⟨(t-a)/(b-a), div_pos (sub_pos.mpr h) pos,
    (div_lt_one pos).mpr (by linarith),?_⟩
  have aux := div_mul_cancel₀ (t-a) pos.ne'
  linarith only [aux]

def sharedRhs (t : ℝ) : Fin 26 → ℝ :=
  fun i => if i = 18 then t-3 else if i = 19 then 3-t else (sharedB 0 i : ℝ)

def sharedAt (t r : ℝ) (k : ℕ) : Prop :=
  exactSize (realRows sharedRows) (sharedRhs t) (castVec sharedW) r k

theorem sharedRhsCast (t : ℚ) : castVec (sharedB t) = sharedRhs (t : ℝ) := by
  funext i
  fin_cases i <;> simp +decide [castVec,sharedB,sharedRhs]

theorem sharedRhsMix (a b z : ℝ) :
    mix z (sharedRhs a) (sharedRhs b) = sharedRhs ((1-z)*a+z*b) := by
  funext i
  by_cases h : i = 18
  · simp [mix, sharedRhs,h]
    ring
  by_cases k : i = 19
  · simp [mix, sharedRhs,k]
    ring
  simp [mix, sharedRhs,h,k]
  ring

theorem sharedInterval {a b p q d v t : ℝ} {k₁ k₂ k : ℕ}
    (left : sharedAt a p k₁) (right : sharedAt b q k₂)
    (anchor : sharedAt d v k) (hd : a < d) (hd' : d < b)
    (ht : a < t) (ht' : t < b) (f : ℝ → ℝ)
    (aff : ∀ z, (1-z)*p+z*q = f ((1-z)*a+z*b))
    (level : f d = v) : sharedAt t (f t) k := by
  obtain ⟨z,hz,hz',eq⟩ := chordParameters hd hd'
  obtain ⟨s,hs,hs',eq'⟩ := chordParameters ht ht'
  obtain ⟨x,hx⟩ := left.1
  obtain ⟨y,hy⟩ := right.1
  have known : exactSize (realRows sharedRows) (mix z (sharedRhs a) (sharedRhs b))
      (castVec sharedW) ((1-z)*p+z*q) k := by
    rw [sharedRhsMix,aff,eq,level]
    exact anchor
  have out := chordSize hx.1 hy.1 hz hz' hs hs' known
  rw [sharedRhsMix,aff,eq'] at out
  exact out

theorem sharedAnchorK0 : sharedAt (0) (1/2) 4 := by
  have h := shareExactK0
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK1 : sharedAt (10/3) (5/6) 4 := by
  have h := shareExactK1
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK2 : sharedAt (20/3) (7/6) 4 := by
  have h := shareExactK2
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK3 : sharedAt (157/12) (98/51) 5 := by
  have h := shareExactK3
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK4 : sharedAt (39/2) (91/34) 5 := by
  have h := shareExactK4
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchor20 : sharedAt (20) (47/17) 6 := by
  have h := shareExact20
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK6 : sharedAt (64/3) (3) 5 := by
  have h := shareExactK6
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK7 : sharedAt (1199/48) (31/8) 6 := by
  have h := shareExactK7
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK8 : sharedAt (229/8) (19/4) 5 := by
  have h := shareExactK8
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK9 : sharedAt (461/16) (269/56) 5 := by
  have h := shareExactK9
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedAnchorK10 : sharedAt (29) (34/7) 5 := by
  have h := shareExactK10
  rw [sharedRhsCast] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at h
  exact h

theorem sharedCell1 (t : ℝ) (left : 0 < t) (right : t < 20/3) :
    sharedAt t ((5+t)/10) 4 := by
  exact sharedInterval sharedAnchorK0 sharedAnchorK2 sharedAnchorK1
    (by norm_num) (by norm_num) left right (fun t => (5+t)/10)
    (by intro z; ring) (by norm_num)

theorem sharedCell2 (t : ℝ) (left : 20/3 < t) (right : t < 39/2) :
    sharedAt t ((13+4*t)/34) 5 := by
  exact sharedInterval sharedAnchorK2 sharedAnchorK4 sharedAnchorK3
    (by norm_num) (by norm_num) left right (fun t => (13+4*t)/34)
    (by intro z; ring) (by norm_num)

theorem sharedCell3 (t : ℝ) (left : 39/2 < t) (right : t < 64/3) :
    sharedAt t ((-13+3*t)/17) 6 := by
  exact sharedInterval sharedAnchorK4 sharedAnchorK6 sharedAnchor20
    (by norm_num) (by norm_num) left right (fun t => (-13+3*t)/17)
    (by intro z; ring) (by norm_num)

theorem sharedCell4 (t : ℝ) (left : 64/3 < t) (right : t < 229/8) :
    sharedAt t ((-53+6*t)/25) 6 := by
  exact sharedInterval sharedAnchorK6 sharedAnchorK8 sharedAnchorK7
    (by norm_num) (by norm_num) left right (fun t => (-53+6*t)/25)
    (by intro z; ring) (by norm_num)

theorem sharedCell5 (t : ℝ) (left : 229/8 < t) (right : t < 29) :
    sharedAt t ((-24+2*t)/7) 5 := by
  exact sharedInterval sharedAnchorK8 sharedAnchorK10 sharedAnchorK9
    (by norm_num) (by norm_num) left right (fun t => (-24+2*t)/7)
    (by intro z; ring) (by norm_num)

/-- Six breakpoints and five open intervals, quantifying all real delays.
The profile is a synthetic sensitivity analysis, not additional observations. -/
theorem sharedDiagram :
    sharedAt 0 (1/2) 4 ∧
    sharedAt (20/3) (7/6) 4 ∧
    sharedAt (39/2) (91/34) 5 ∧
    sharedAt (64/3) 3 5 ∧
    sharedAt (229/8) (19/4) 5 ∧
    sharedAt 29 (34/7) 5 ∧
    (∀ t : ℝ, 0 < t → t < 20/3 → sharedAt t ((5+t)/10) 4) ∧
    (∀ t : ℝ, 20/3 < t → t < 39/2 → sharedAt t ((13+4*t)/34) 5) ∧
    (∀ t : ℝ, 39/2 < t → t < 64/3 → sharedAt t ((-13+3*t)/17) 6) ∧
    (∀ t : ℝ, 64/3 < t → t < 229/8 → sharedAt t ((-53+6*t)/25) 6) ∧
    (∀ t : ℝ, 229/8 < t → t < 29 → sharedAt t ((-24+2*t)/7) 5) := by
  exact ⟨sharedAnchorK0,sharedAnchorK2,sharedAnchorK4,sharedAnchorK6,sharedAnchorK8,
    sharedAnchorK10,sharedCell1,sharedCell2,sharedCell3,sharedCell4,sharedCell5⟩

theorem sharedSamples :
    sharedAt 0 (1/2) 4 ∧ sharedAt 3 (4/5) 4 ∧ sharedAt 13 (65/34) 5 ∧
    sharedAt 29 (34/7) 5 ∧ sharedAt 20 (47/17) 6 := by
  refine ⟨sharedAnchorK0, ?_, ?_, sharedAnchorK10, sharedAnchor20⟩
  · have h := sharedCell1 3 (by norm_num) (by norm_num)
    rwa [show (5+(3:ℝ))/10 = 4/5 by norm_num] at h
  · have h := sharedCell2 13 (by norm_num) (by norm_num)
    rwa [show (13+4*(13:ℝ))/34 = 65/34 by norm_num] at h

theorem sharedUnique {t r s : ℝ} {k m : ℕ}
    (a : sharedAt t r k) (b : sharedAt t s m) : r = s ∧ k = m := by
  obtain ⟨⟨x,hx⟩,⟨u,hu,ku⟩,lok⟩ := a
  obtain ⟨⟨y,hy⟩,⟨v,hv,mv⟩,lom⟩ := b
  have e := le_antisymm (hx.2 s y hy.1) (hy.2 r x hx.1)
  subst s
  exact ⟨rfl,le_antisymm ((lok v hv).trans mv.le) ((lom u hu).trans ku.le)⟩

theorem sharedSamplingFailure :
    (∀ t : ℝ, t ∈ ({0,3,13,29,20/3,39/2,64/3,229/8} : Set ℝ) →
      ∀ r k, sharedAt t r k → k ≤ 5) ∧
    ∃ t r : ℝ, 0 < t ∧ t < 29 ∧ sharedAt t r 6 := by
  obtain ⟨a,b,c,d,e⟩ := sharedSamples
  refine ⟨?_,20,47/17,by norm_num,by norm_num,e⟩
  intro t ht r k h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht <;> subst t
  · rw [(sharedUnique h a).2]; decide
  · rw [(sharedUnique h b).2]; decide
  · rw [(sharedUnique h c).2]
  · rw [(sharedUnique h d).2]
  · rw [(sharedUnique h sharedAnchorK2).2]; decide
  · rw [(sharedUnique h sharedAnchorK4).2]
  · rw [(sharedUnique h sharedAnchorK6).2]
  · rw [(sharedUnique h sharedAnchorK8).2]

end
end IntervalCertificates
