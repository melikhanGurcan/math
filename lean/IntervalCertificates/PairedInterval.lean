import IntervalCertificates.PairedExchanges

/- The two classes inside a chosen block may be reassigned within that block,
   keeping the local class sizes fixed. All other observations stay put.
   Certificates use the global class sizes and score margin. -/
namespace IntervalCertificates.Acoustic.Paired

def pool (a b : Cell) : Cell :=
  ⟨a.pos + b.pos, a.flat + b.flat, a.neg + b.neg⟩

/-- The maximum decrease of the local sum in the first class. -/
def capacity (a b : Cell) : ℕ :=
  min a.pos (b.neg + b.flat) + min b.neg (a.pos + a.flat)

theorem capacityFormula (a b : Cell) :
    total a + best (flip (pool a b)) (size a) = (capacity a b : ℤ) := by
  simp only [total, best, flip, pool, size, capacity]
  omega

/-- Enlarging a block cannot shrink its capacity. -/
theorem capacityMono (a b c d : Cell) :
    capacity a b ≤ capacity (pool a c) (pool b d) := by
  simp only [capacity, pool]
  omega

theorem capacityLength (a b : Cell) : capacity a b ≤ size a + size b := by
  simp only [capacity, size]
  omega

/-- A new first-class histogram is any subtable with the original
    first-class cardinality. The other class gets its complement. -/
theorem capacitySharp (a b : Cell) :
    (∀ c, takes (pool a b) c (size a) → total a - total c ≤ capacity a b) ∧
    (∃ c, takes (pool a b) c (size a) ∧ total a - total c = capacity a b) := by
  have eq (c : Cell) : total (flip c) = -total c := by simp [total, flip]
  have fx := capacityFormula a b
  constructor
  · intro c hc
    have hm := exchangeMax _ _ _ ((reflected _ _ _).mpr hc)
    rw [eq] at hm
    omega
  · have hs : size a ≤ size (flip (pool a b)) := by
      simp only [size, flip, pool]
      omega
    obtain ⟨ht, he⟩ := attainable _ _ hs
    refine ⟨flip (top (flip (pool a b)) (size a)), ?_, ?_⟩
    · exact (reflected _ _ _).mpr ht
    rw [eq, sub_neg_eq_add, he]
    exact fx

/-- Given global tables A,B and their local portions a,b, this margin is
    obtained by moving the local first-class score from total a to total c. -/
def reallocated (A B a c : Cell) : ℤ :=
  (total A - total a + total c) * size B -
  (total B + total a - total c) * size A

theorem blockIff (A B a b : Cell) :
    (∃ c, takes (pool a b) c (size a) ∧ reallocated A B a c ≤ 0) ↔
    margin A B ≤ (size A + (size B : ℤ)) * capacity a b := by
  have e (c : Cell) :
      reallocated A B a c = margin A B - (size A + (size B : ℤ)) * (total a - total c) := by
    unfold reallocated margin
    ring
  obtain ⟨hu, c, hc, he⟩ := capacitySharp a b
  constructor
  · rintro ⟨y,hy,h⟩
    rw [e] at h
    exact (sub_nonpos.mp h).trans (mul_le_mul_of_nonneg_left (hu _ hy) (by omega))
  intro h
  exact ⟨c, hc, by rw [e, he]; exact sub_nonpos.mpr h⟩

end IntervalCertificates.Acoustic.Paired
