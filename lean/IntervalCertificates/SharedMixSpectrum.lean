import IntervalCertificates.SharedMixRow

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
open Finset
open scoped Classical
noncomputable section

variable {Y : Type} {a : Finset Y} {W D : Y → ℕ} {ε : Y → ℝ} {C : ℕ}

theorem privateSites [Countable Y] (R : ℝ) (pos : 0 ≤ R) :
    ∃ p : Y → ℕ → ℝ, (∀ i j, 3*R < p i j) ∧
      ∀ i j k l z, |z - p i j| ≤ R → |z - p k l| ≤ R → i = k ∧ j = l := by
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Y × ℕ)
  let p := fun i j => 3*R + 1 + (f (i,j) : ℝ) * (2*R+1)
  have grow (i j k l) (lt : f (i,j) < f (k,l)) : p i j + 2*R < p k l := by
    have q : (f (i,j) : ℝ) + 1 ≤ (f (k,l) : ℝ) := by exact_mod_cast lt
    have u := mul_le_mul_of_nonneg_right q (show 0 ≤ 2*R+1 by linarith)
    unfold p
    linarith
  refine ⟨p,?_,?_⟩
  · intro i j
    have base := mul_nonneg (Nat.cast_nonneg (α := ℝ) (f (i,j))) (show 0 ≤ 2*R+1 by linarith)
    unfold p
    linarith
  intro i j k l z left right
  have x := abs_le.mp left
  have y := abs_le.mp right
  rcases lt_trichotomy (f (i,j)) (f (k,l)) with lt|eq|gt
  · linarith [grow i j k l lt]
  · exact Prod.mk.inj (inj eq)
  linarith [grow k l i j gt]

theorem atMostOne {s : Y → ℕ} (upper : ∀ i ∈ a, s i ≤ C)
    (one : ∀ i ∈ a, 0 < s i → ∀ j ∈ a, 0 < s j → i = j) :
    (∑ i ∈ a, s i) ≤ C := by
  by_cases someRow : ∃ i ∈ a, 0 < s i
  · obtain ⟨i,hi,live⟩ := someRow
    rw [sum_eq_single_of_mem i hi]
    · exact upper i hi
    intro j hj ne
    exact Nat.eq_zero_of_not_pos (fun good => ne (one j hj good i hi live))
  rw [sum_eq_zero (fun i hi => Nat.eq_zero_of_not_pos (fun good => someRow ⟨i,hi,good⟩))]
  exact Nat.zero_le _

/-- The pooled maximum is witnessed at zero. At negative centres only
    the divided row can score. Far to the right only a private row can score.
    At all intervening centres the per-row scores cannot exceed those at zero. -/
theorem sufficient [Countable Y] (radii : ∀ i ∈ a, 0 ≤ ε i)
    (enough : ∀ i ∈ a, 0 < D i → 0 < W i) (h : profile a W D ε C) :
    ∃ t, realizes a W D ε t C := by
  obtain ⟨x,legal,total,one⟩ := normal h
  let R := ∑ i ∈ a, ε i
  have nonneg : 0 ≤ R := sum_nonneg radii
  have width (i : Y) (hi : i ∈ a) : 0 ≤ ε i ∧ ε i ≤ R :=
    ⟨radii i hi,single_le_sum radii hi⟩
  obtain ⟨p,far,sep⟩ := privateSites (Y := Y) R nonneg
  let t (i) := place (p i) (ε i) (W i) (x i)
  have rows (i) (hi : i ∈ a) : peak (W i) (D i) (ε i) (t i) :=
    row (legal i hi) (width i hi) (far i) (fun j k z l r => (sep i j i k z l r).2) (enough i hi)
  refine ⟨t,rows,?_,0,?_⟩
  · intro z
    let s (i) := countAt (W i) (D i) (ε i) (t i) z
    have upper (i) (hi : i ∈ a) : s i ≤ C := ((rows i hi).1 z).trans (h.1 i hi)
    have active (i) (pos : 0 < s i) : ∃ j, |z - t i j| ≤ ε i := by
      obtain ⟨j,hj⟩ := card_pos.mp pos
      exact ⟨j,(mem_filter.mp hj).2⟩
    by_cases near : z ≤ 2 * R
    · by_cases mid : 0 ≤ z
      · apply le_trans _ total.le
        apply sum_le_sum
        intro i hi
        apply le_trans _ (card_range (x i)).le
        apply card_le_card
        intro j hj
        exact mem_range.mpr ((nearHit (width i hi) (far i) near (mem_filter.mp hj).2).2.1 mid)
      have use (i) (hi : i ∈ a) (pos : 0 < s i) : divided (ε i) (W i) (x i) := by
        obtain ⟨j,hj⟩ := active i pos
        exact (nearHit (width i hi) (far i) near hj).2.2 (lt_of_not_ge mid)
      exact atMostOne upper fun i hi l j hj r => one i hi (use i hi l) j hj (use j hj r)
    apply atMostOne upper
    intro i hi l j hj r
    obtain ⟨u,hu⟩ := active i l
    obtain ⟨v,hv⟩ := active j r
    exact (sep i _ j _ z (farHit (width i hi) (lt_of_not_ge near) hu).2
      (farHit (width j hj) (lt_of_not_ge near) hv).2).1
  rw [← total]
  exact sum_congr rfl (fun i hi => origin (legal i hi) (width i hi) (far i))

/-- For indexed real records with one shared centre and arbitrary nonnegative
    radii, the integer profile test is necessary and sufficient. -/
theorem oneWindow [Countable Y] (radii : ∀ i ∈ a, 0 ≤ ε i)
    (enough : ∀ i ∈ a, 0 < D i → 0 < W i) :
    (∃ t, realizes a W D ε t C) ↔ profile a W D ε C :=
  ⟨fun ⟨_,g⟩ => necessary g,sufficient radii enough⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
