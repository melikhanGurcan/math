import IntervalCertificates.BudgetSchedule

namespace IntervalCertificates.Acoustic.Budget.Schedule
open Finset
noncomputable section

variable {I : Type} {n N g : ℕ} (s : Schedule I n N g)

theorem minLag (i : I) {W : ℝ} (lo : s.base - 2 ≤ W) : 14 ≤ W - 2*s.pos i := by
  have u := (s.wallBounds (s.tag i)).2
  unfold outer at u
  unfold pos
  linarith [s.offsetBound i]

/-- The time assigned to a different ordered pair would require a
    difference outside the open four-unit allowance. -/
theorem alternate (i : I) (a b : Fin N) (W : ℝ)
    (lo : s.base - 2 ≤ W) (hi : W ≤ s.outer + 2)
    (ne : ¬(a = s.first i ∧ b = s.last i)) :
    4 ≤ |s.t b - s.t a - (W - 2*s.pos i)| := by
  by_contra h
  have close := abs_lt.mp (lt_of_not_ge h)
  have lt : a < b := by
    rcases lt_trichotomy a b with l|e|r
    · exact l
    · linarith [congrArg s.t e,s.minLag i lo]
    linarith [(s.increasing r).1,s.minLag i lo]
  have ordinary : b.val < n := by
    by_contra bad
    have late := (s.increasing lt).2 (le_of_not_gt bad)
    linarith [s.coordinate i]
  have far := s.distinct a b _ _ lt ordinary (s.order i) (s.ordinary i) ne
  have w := s.wallBounds (s.tag i)
  unfold pos offset at close
  unfold outer at hi w
  apply (not_lt.mpr far)
  rw [abs_lt]
  constructor <;> linarith

theorem separated : Separated s.room := by
  refine ⟨s.small,?_,?_,s.wallApart,?_,s.alternate⟩
  · intro a b ne
    change 6 ≤ |s.t a - s.t b|
    rcases lt_or_gt_of_ne ne with l|r
    · exact (show (6:ℝ) ≤ -(s.t a - s.t b) by
        linarith [(s.increasing l).1]).trans (neg_le_abs _)
    exact (show (6:ℝ) ≤ s.t a - s.t b by
      linarith [(s.increasing r).1]).trans (le_abs_self _)
  · intro j
    change s.base - 2 ≤ s.wall j ∧ s.wall j ≤ s.outer + 2
    have := s.wallBounds j
    constructor <;> linarith
  · intro i
    change s.offset i = s.wall (s.tag i) - 2*s.pos i
    unfold pos
    ring

theorem uniqueSites : Function.Injective s.pos := by
  intro i k eq
  have f := s.wallBounds (s.tag k)
  have e : s.first k = s.first i ∧ s.last k = s.last i := by
    by_contra h
    have g := s.alternate i _ _ (s.wall (s.tag k)) (by linarith) (by linarith) h
    rw [eq] at g
    have p : s.t (s.last k) - s.t (s.first k) - (s.wall (s.tag k) - 2*s.pos k) = 0 := by
      unfold pos offset
      ring
    norm_num [p] at g
  apply s.simple i k _ e.1.symm e.2.symm
  by_contra h
  have v := s.wallApart (s.tag i) (s.tag k) h
  unfold pos offset at eq
  rw [e.1,e.2] at eq
  exact (not_lt.mpr v) (by rw [abs_lt]; constructor <;> linarith)

variable [Fintype I] [DecidableEq I]

/-- The separated construction with independent real perturbations and
    arbitrary nonnegative budgets, including no occupied sites. -/
theorem exactCounts (d f : Bool → ℕ) (q : ℕ) :
    Feasible s.room d f q ↔ ∃ j : Fin g,
      Admitted N (Fintype.card I) (cap d) (cap f) (band s.room j).card
        ((band s.room j).biUnion (edge s.room)).card (matching s.room j).card q := by
  letI : Nonempty (Fin g) := ⟨⟨0,s.hg⟩⟩
  letI : Nonempty (Fin N) := ⟨s.initial⟩
  simpa only [Fintype.card_fin] using formula s.separated d f q

end
end IntervalCertificates.Acoustic.Budget.Schedule
