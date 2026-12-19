import IntervalCertificates.BudgetFormula

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

/-- Numerical construction of Section 2. Sites are indexed by I,
    group tags by Fin g and the complete label list by Fin N.
    Only the first n labels occur in the graphs. -/
structure Schedule (I : Type) (n N g : ℕ) where
  hn : 2 ≤ n
  hN : n ≤ N
  hg : 1 ≤ g
  t : Fin N → ℝ
  first : I → Fin N
  last : I → Fin N
  order : ∀ i, first i < last i
  ordinary : ∀ i, (last i).val < n
  tag : I → Fin g
  simple : ∀ i k, tag i = tag k → first i = first k → last i = last k → i = k
  shift : Bool → Fin N → ℝ
  small : ∀ y a, |shift y a| < 1
  gap : ∀ a b : Fin N, a < b → b.val < n → 8*(g : ℝ) + 8 ≤ t b - t a
  distinct : ∀ a b c d : Fin N, a < b → b.val < n → c < d → d.val < n →
    ¬(a = c ∧ b = d) → 8*(g : ℝ) + 8 ≤ |(t b - t a) - (t d - t c)|
  late : ∀ a b : Fin N, b.val = a.val + 1 → n ≤ b.val →
    t ⟨n-1,by omega⟩ - t ⟨0,by omega⟩ + 12 + 8*((g : ℝ)-1) + 6 < t b - t a

namespace Schedule
variable {I : Type} {n N g : ℕ} (s : Schedule I n N g)

def initial : Fin N := ⟨0,by have := s.hn; have := s.hN; omega⟩
def final : Fin N := ⟨n-1,by have := s.hn; have := s.hN; omega⟩
def base := s.t s.final - s.t s.initial + 12
def outer := s.base + 8*((g : ℝ)-1)
def wall (j : Fin g) := s.base + 8*(j.val : ℝ)
def offset (i : I) := s.t (s.last i) - s.t (s.first i)
def pos (i : I) := (s.wall (s.tag i) - s.offset i)/2

def room : Room I (Fin N) (Fin g) where
  t := s.t
  pos := s.pos
  shift := s.shift
  lo := s.base - 2
  hi := s.outer + 2
  first := s.first
  last := s.last
  tag := s.tag
  wall := s.wall

include s in
theorem countGroups : 1 ≤ (g : ℝ) := by exact_mod_cast s.hg

theorem offsetBound (i : I) : 8*(g : ℝ) + 8 ≤ s.offset i :=
  s.gap _ _ (s.order i) (s.ordinary i)

theorem baseBound : 8*(g : ℝ) + 8 + 12 ≤ s.base := by
  have h := s.hn
  have a : s.initial < s.final := by
    change 0 < n - 1
    omega
  have b : s.final.val < n := by
    change n - 1 < n
    omega
  unfold base
  linarith [s.gap _ _ a b]

theorem outerBound : 28 ≤ s.outer := by
  unfold outer
  linarith [s.baseBound,s.countGroups]

theorem wallBounds (j : Fin g) : s.base ≤ s.wall j ∧ s.wall j ≤ s.outer := by
  have u : (0:ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.zero_le _
  have v : (j.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.isLt
  unfold wall outer
  constructor <;> linarith

theorem wallApart (j k : Fin g) (ne : j ≠ k) : 8 ≤ |s.wall j - s.wall k| := by
  unfold wall
  rcases lt_or_gt_of_ne ne with e|e
  · have v : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
      exact_mod_cast (show j.val + 1 ≤ k.val from e)
    exact (show (8:ℝ) ≤ -(s.base + 8*(j.val : ℝ) - (s.base + 8*(k.val : ℝ))) by
      linarith).trans (neg_le_abs _)
  have v : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show k.val + 1 ≤ j.val from e)
  exact (show (8:ℝ) ≤ s.base + 8*(j.val : ℝ) - (s.base + 8*(k.val : ℝ)) by
    linarith).trans (le_abs_self _)

theorem increasing {a b : Fin N} (ab : a < b) :
    16 ≤ s.t b - s.t a ∧ (n ≤ b.val → s.outer + 6 < s.t b - s.t a) := by
  suffices aux : ∀ j : ℕ, ∀ z : Fin N, z.val = j → a < z →
      16 ≤ s.t z - s.t a ∧ (n ≤ z.val → s.outer + 6 < s.t z - s.t a) by
    exact aux b.val b rfl ab
  intro j
  induction j with
  | zero =>
    intro z v e
    omega
  | succ j ih =>
    intro z v e
    by_cases h : z.val < n
    · exact ⟨by linarith [s.gap _ _ e h,s.countGroups],fun hn => (not_le.mpr h hn).elim⟩
    let p : Fin N := ⟨j,by omega⟩
    have adj : z.val = p.val + 1 := v
    have late : s.outer + 6 < s.t z - s.t p := s.late p z adj (le_of_not_gt h)
    have v₀ : a ≤ p := by omega
    have inc : 0 ≤ s.t p - s.t a := by
      rcases eq_or_lt_of_le v₀ with eq|lt
      · rw [eq]; simp
      linarith [(ih p rfl lt).1]
    exact ⟨by linarith [s.outerBound],fun _ => by linarith⟩

theorem coordinate (i : I) : 6 ≤ s.pos i := by
  have ha : s.t s.initial ≤ s.t (s.first i) := by
    have ha : s.initial ≤ s.first i := Nat.zero_le _
    rcases eq_or_lt_of_le ha with e|lt
    · exact (congrArg s.t e).le
    linarith [(s.increasing lt).1]
  have hb : s.t (s.last i) ≤ s.t s.final := by
    have hb : s.last i ≤ s.final := by
      change (s.last i).val ≤ n-1
      have := s.ordinary i
      omega
    rcases eq_or_lt_of_le hb with e|lt
    · exact (congrArg s.t e).le
    linarith [(s.increasing lt).1]
  have c := (s.wallBounds (s.tag i)).1
  unfold base at c
  unfold pos offset
  linarith

end Schedule
end
end IntervalCertificates.Acoustic.Budget
