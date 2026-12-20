import IntervalCertificates.PairedInterval

/- Local exchanges with an upper budget. The margin uses both whole
   classes, while the witnesses select only from the local tables. -/
namespace IntervalCertificates.Acoustic.Paired

/-- At most k disjoint exchanges, each using one position of each class. -/
def capped (a b : Cell) (k : ℕ) : ℕ :=
  min k (min a.pos (b.neg + b.flat)) + min k (min b.neg (a.pos + a.flat))

theorem cappedForm (a b : Cell) (k : ℕ) :
    capped a b k = min (capacity a b) (min (2*k) (k + min a.pos b.neg)) := by
  simp only [capped, capacity]
  omega

theorem cappedMono (a b c d : Cell) (k j : ℕ) (h : k ≤ j) :
    capped a b k ≤ capped (pool a c) (pool b d) j := by
  simp only [capped, pool]
  omega

private theorem cross (p q s t k : ℕ) (ht : t ≤ k) :
    (min t p : ℤ) - (↑(t - (q + s)) : ℤ) ≤ ↑(min k (min p (q + s))) := by
  omega

theorem budgetBound (a b : Cell) (t k : ℕ) (h : t ≤ k) :
    best a t + best (flip b) t ≤ (capped a b k : ℤ) := by
  have x := cross a.pos b.neg b.flat t k h
  have y := cross b.neg a.pos a.flat t k h
  simp only [capped, best, flip, Nat.cast_add]
  omega

/-- Stop as soon as the two productive lists are exhausted. Forcing
    additional exchanges need not preserve the maximum. -/
theorem cappedChoice (a b : Cell) (k : ℕ) :
    ∃ t, t ≤ k ∧ t ≤ size a ∧ t ≤ size b ∧
      best a t + best (flip b) t = (capped a b k : ℤ) := by
  let t := min k (max a.pos b.neg)
  let r := min t (min (a.pos+a.flat) (b.neg+b.flat))
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · dsimp [r, t]; omega
  · dsimp [size, r]; omega
  · dsimp [size, r]; omega
  have h : min r a.pos = min k (min a.pos (b.neg + b.flat)) := by dsimp [r, t]; omega
  have g : min r b.neg = min k (min b.neg (a.pos + a.flat)) := by dsimp [r, t]; omega
  have u : r - (a.pos+a.flat) = 0 := by dsimp [r]; omega
  have v : r - (b.neg+b.flat) = 0 := by dsimp [r]; omega
  simp only [best, capped, flip, u, v, h, g, Nat.cast_add, Nat.cast_zero, sub_zero]

theorem budgetSharp (a b : Cell) (k : ℕ) :
    (∀ t x y, t ≤ k → takes a x t → takes b y t → total x - total y ≤ capped a b k) ∧
    (∃ t x y, t ≤ k ∧ takes a x t ∧ takes b y t ∧ total x - total y = capped a b k) := by
  have e (z : Cell) : total (flip z) = -total z := by simp [total, flip]
  constructor
  · intro t x y ht hx hy
    have u := exchangeMax a x t hx
    have v := exchangeMax _ _ _ ((reflected b y t).mpr hy)
    rw [e] at v
    rw [sub_eq_add_neg]
    exact le_trans (add_le_add u v) (budgetBound a b t k ht)
  obtain ⟨t, ht, ha, hb, h⟩ := cappedChoice a b k
  obtain ⟨hx, ux⟩ := attainable a t ha
  have hb' : t ≤ size (flip b) := by simp only [size,flip] at *; omega
  obtain ⟨hy,uy⟩ := attainable (flip b) t hb'
  refine ⟨t, _, flip (top (flip b) t), ht, hx, (reflected (flip b) _ _).mpr hy, ?_⟩
  rw [e, sub_neg_eq_add, ux, uy, h]

theorem budgetIff (A B a b : Cell) (k : ℕ) :
    (∃ t x y, t ≤ k ∧ takes a x t ∧ takes b y t ∧ after A B x y ≤ 0) ↔
    margin A B ≤ (size A + (size B : ℤ)) * capped a b k := by
  obtain ⟨hu, t, x, y, ht, hx, hy, he⟩ := budgetSharp a b k
  constructor
  · rintro ⟨r, u, v, hr, h₁, h₂, h⟩
    rw [drop] at h
    exact (sub_nonpos.mp h).trans (mul_le_mul_of_nonneg_left (hu _ _ _ hr h₁ h₂) (by omega))
  intro h
  exact ⟨t, x, y, ht, hx, hy, by rw [drop, he]; exact sub_nonpos.mpr h⟩

/-- If the unconstrained block suffices, this is the least swap budget. -/
theorem budgetThreshold (a b : Cell) (r k : ℕ) :
    r ≤ capped a b k ↔ r ≤ capacity a b ∧
      max ((r + 1) / 2) (r - min a.pos b.neg) ≤ k := by
  rw [cappedForm]
  omega

end IntervalCertificates.Acoustic.Paired
