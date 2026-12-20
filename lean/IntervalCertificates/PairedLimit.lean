import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A budget for one change in the lookup offset. The earlier cell excludes
   its right endpoint. The later cell includes its left endpoint. -/
namespace IntervalCertificates.Acoustic.Paired.JumpLimit

/-- An exact real test, including touching cells and a final singleton. -/
theorem gap (a b c d B : ℝ) (ab : a < b) (bc : b ≤ c) (cd : c ≤ d) :
    (∃ x y : ℝ, a ≤ x ∧ x < b ∧ c ≤ y ∧ y ≤ d ∧ |y - x| ≤ B) ↔ c - b < B := by
  constructor
  · rintro ⟨x, y, _, xb, cy, _, h⟩
    have t := (le_abs_self (y-x)).trans h
    linarith
  · intro h
    have m : max a (c - B) < b := max_lt ab (by linarith)
    refine ⟨max a (c-B), c, le_max_left _ _, m, le_rfl, cd, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (m.le.trans bc))]
    have t : c-B ≤ max a (c-B) := le_max_right _ _
    linarith

/-- Use the very same point in a cell, including a singleton. -/
theorem diagonal (a B : ℝ) (h : 0 ≤ B) : |a - a| ≤ B := by simpa using h

/-- Once the unaffected totals lie strictly between zero and their
    counts, adding a high score raises the mean. A low score lowers it. -/
theorem adding (z n x : ℝ) (lo : 0 < z) (hi : z < n) :
    (x = 1 → z / n < (z + x) / (n + 1)) ∧
    (x ≤ 0 → (z + x) / (n + 1) < z / n) := by
  have t := lo.trans hi
  have u : 0 < n + 1 := by linarith
  constructor
  · intro h
    rw [div_lt_div_iff₀ t u, h]
    linarith
  · intro h
    rw [div_lt_div_iff₀ u t]
    have m := mul_nonpos_of_nonpos_of_nonneg h t.le
    linarith

/-- Contrast if the current observation is assigned to S, X or O. -/
noncomputable def inS (z n w m x : ℝ) := z / n - (w + x) / (m + 1)
noncomputable def inX (z n w m : ℝ) := z / n - w / m
noncomputable def inO (z n w m x : ℝ) := (z + x) / (n + 1) - w / m

theorem order (z n w m x : ℝ) (a : 0 < z) (b : z < n) (c : 0 < w) (d : w < m) :
    (x = 1 → inS z n w m x < inX z n w m ∧ inX z n w m < inO z n w m x) ∧
    (x ≤ 0 → inO z n w m x < inX z n w m ∧ inX z n w m < inS z n w m x) := by
  have h := adding z n x a b
  have g := adding w m x c d
  unfold inS inO inX
  constructor
  · intro e
    exact ⟨sub_lt_sub_left (g.1 e) _, sub_lt_sub_right (h.1 e) _⟩
  · intro e
    exact ⟨sub_lt_sub_right (h.2 e) _, sub_lt_sub_left (g.2 e) _⟩

/-- Signed digits of the difference of the drop mask and the rise mask.
    The most significant digit is the earliest position. -/
inductive Move
  | drop | equal | rise

noncomputable def signed : List Move → ℤ :=
  List.rec (motive := fun _ => ℤ) 0 fun m xs acc =>
    match m with
    | .drop => 2^xs.length + acc
    | .equal => acc
    | .rise => acc - 2^xs.length

def riseOrEnd : List Move → Prop :=
  List.rec (motive := fun _ => Prop) True fun m _ acc =>
    match m with
    | .drop => False
    | .equal => acc
    | .rise => True

theorem digitBound (xs : List Move) :
    -(2^xs.length : ℤ) < signed xs ∧ signed xs < (2^xs.length : ℤ) := by
  induction xs with
  | nil => simp [signed]
  | cons m xs ih =>
    cases m <;> simp only [signed, List.length_cons, pow_succ] at ih ⊢ <;> omega

theorem sign (xs : List Move) : signed xs ≤ 0 ↔ riseOrEnd xs := by
  induction xs with
  | nil => simp [signed, riseOrEnd]
  | cons m xs ih =>
    have h := digitBound xs
    cases m with
    | equal => exact ih
    | drop =>
      change ((2:ℤ)^xs.length + signed xs ≤ 0 ↔ False)
      constructor
      · intro y; omega
      · intro f; exact f.elim
    | rise =>
      change (signed xs - (2:ℤ)^xs.length ≤ 0 ↔ True)
      exact ⟨fun _ => trivial, fun _ => by omega⟩

/-- At a drop of place value p, subtract one from the signed mask.
    Its bit at p is zero exactly when the next change is a rise or absent.
    The higher digits may be arbitrary, including a negative contribution. -/
theorem borrow (xs : List Move) (k : ℤ) :
    let p : ℤ := 2^xs.length
    ((p + signed xs - 1 + k*(2*p)) % (2*p) < p) ↔ riseOrEnd xs := by
  dsimp only
  rw [Int.add_mul_emod_self_right, ← sign]
  have h := digitBound xs
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The recorded signs describe a walk that never goes below base. -/
def survives (base here : ℝ) (xs : List Move) : Prop :=
  List.rec (motive := fun _ => ℝ → Prop) (fun _ => True)
    (fun m _ next z =>
      match m with
      | .equal => next z
      | .drop => ∃ y : ℝ, y < z ∧ base ≤ y ∧ next y
      | .rise => ∃ y : ℝ, z < y ∧ base ≤ y ∧ next y) xs here

theorem minimumSuffix (x : ℝ) (xs : List Move)
    (ok : survives x x xs) : riseOrEnd xs := by
  induction xs with
  | nil => trivial
  | cons m xs ih =>
    cases m with
    | equal => exact ih ok
    | rise => trivial
    | drop =>
      obtain ⟨y, u, v, _⟩ := ok
      exact (not_lt.mpr v u).elim

/-- At an earliest minimum after position zero the preceding value is
    larger, and the subtraction test keeps that drop for every higher prefix. -/
theorem keepEarliest (before here : ℝ) (xs : List Move) (k : ℤ)
    (least : here ≤ before) (first : before ≠ here)
    (tail : survives here here xs) :
    let p : ℤ := 2^xs.length
    here < before ∧ (p + signed xs - 1 + k*(2*p)) % (2*p) < p := by
  exact ⟨lt_of_le_of_ne least first.symm, (borrow xs k).mpr (minimumSuffix here xs tail)⟩

end IntervalCertificates.Acoustic.Paired.JumpLimit
