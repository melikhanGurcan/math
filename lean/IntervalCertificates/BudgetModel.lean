import IntervalCertificates.BudgetBounds

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

/-- Times and site coordinates are real. The two receivers measure
    the same sites, wall and emissions, with a relative clock offset.
    The final four fields are annotations for the graph calculation. -/
structure Room (I L G : Type) where
  t : L → ℝ
  pos : I → ℝ
  shift : Bool → L → ℝ
  lo : ℝ
  hi : ℝ
  first : I → L
  last : I → L
  tag : I → G
  wall : G → ℝ

/-- Retain direct and reflected arrivals independently. The assignments
    on discarded paths and silent sites are ignored. -/
structure Readout (I L : Type) where
  A : Finset I
  E : Finset I
  a : I → L
  b : I → L

variable {I L G : Type}

def receiver : Bool → ℝ
  | false => 0
  | true => 1

def centre (z : Room I L G) (y : Bool) (l : L) : ℝ :=
  z.t l - receiver y + z.shift y l

def Timed (z : Room I L G) (W c : ℝ) (e : I → ℝ)
    (S : Finset I) (y : Bool) (a : Readout I L) : Prop :=
  (∀ i ∈ S, i ∈ a.A →
    |e i + z.pos i - receiver y + c * receiver y - centre z y (a.a i)| ≤ 1) ∧
  (∀ i ∈ S, i ∈ a.E →
    |e i + W - z.pos i - receiver y + c * receiver y - centre z y (a.b i)| ≤ 1)

def Paired (p : Bool → Readout I L) (i : I) : Prop :=
  ∃ y, i ∈ (p y).A ∧ i ∈ (p y).E

/-- Numeric separation tests. The last inequality excludes every
    alternative ordered pair using only differences and the wall interval. -/
structure Separated (z : Room I L G) : Prop where
  noise : ∀ y l, |z.shift y l| < 1
  apart : ∀ a b, a ≠ b → 6 ≤ |z.t a - z.t b|
  interior : ∀ j, z.lo ≤ z.wall j ∧ z.wall j ≤ z.hi
  grid : ∀ j k, j ≠ k → 8 ≤ |z.wall j - z.wall k|
  length : ∀ i, z.t (z.last i) - z.t (z.first i) = z.wall (z.tag i) - 2*z.pos i
  other : ∀ i a b W, z.lo ≤ W → W ≤ z.hi → ¬(a = z.first i ∧ b = z.last i) →
    4 ≤ |z.t b - z.t a - (W - 2*z.pos i)|

variable [DecidableEq I] [DecidableEq L]

def loss (p : Readout I L) (S : Finset I) : ℕ := (S \ p.A).card + (S \ p.E).card

def mask (p : Readout I L) (i : I) : Finset L :=
  (if i ∈ p.A then {p.a i} else ∅) ∪ (if i ∈ p.E then {p.b i} else ∅)

def edge (z : Room I L G) (i : I) : Finset L := {z.first i, z.last i}

def band [Fintype I] [DecidableEq G] (z : Room I L G) (j : G) : Finset I :=
  univ.filter fun i => z.tag i = j

def Valid [Fintype L] (z : Room I L G) (d f : Bool → ℕ)
    (W c : ℝ) (e : I → ℝ) (S : Finset I) (p : Bool → Readout I L) : Prop :=
  z.lo ≤ W ∧ W ≤ z.hi ∧ |c| ≤ 2 ∧
    ∀ y, Timed z W c e S y (p y) ∧ loss (p y) S ≤ d y ∧
          Fintype.card L - f y ≤ (S.biUnion (mask (p y))).card

/-- Feasibility uses the two travel-time equations and receiver budgets.
    No graph annotation or pairing restriction enters the predicate. -/
def Feasible [Fintype L] (z : Room I L G) (d f : Bool → ℕ) (q : ℕ) : Prop :=
  ∃ W c e S p, S.card = q ∧ Valid z d f W c e S p

def cap (d : Bool → ℕ) := min (d false) (d true)

theorem cap_le (d : Bool → ℕ) (y : Bool) : cap d ≤ d y := by
  cases y
  · exact min_le_left ..
  · exact min_le_right ..

theorem cap_at (d : Bool → ℕ) : ∃ y, cap d = d y := by
  by_cases h : d false ≤ d true
  · exact ⟨false,min_eq_left h⟩
  exact ⟨true,min_eq_right (le_of_not_ge h)⟩

theorem mask_iff (p : Readout I L) (i : I) (l : L) :
    l ∈ mask p i ↔ (i ∈ p.A ∧ l = p.a i) ∨ (i ∈ p.E ∧ l = p.b i) := by
  by_cases a : i ∈ p.A <;> by_cases b : i ∈ p.E <;> simp [mask,a,b,or_comm]

end
end IntervalCertificates.Acoustic.Budget
