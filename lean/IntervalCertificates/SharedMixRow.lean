import IntervalCertificates.SharedMixProfile

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
open Finset
open scoped Classical
noncomputable section

def core (e : ℝ) (w u : ℕ) := if divided e w u then w else u

def group (e : ℝ) (w u j : ℕ) := if j < core e w u + w then 0 else j+1

/-- Only a single divided row will use the two locations on the left.
    All far locations p k are private to this row. -/
def place (p : ℕ → ℝ) (e : ℝ) (w u : ℕ) (j : ℕ) : ℝ :=
  if j < core e w u then
    if divided e w u then (if j < u then -e else -3*e) else e
  else p (group e w u j)

variable {w d u j : ℕ} {e z R : ℝ} {p : ℕ → ℝ}

theorem coreBounds (ok : contributes e w d u) : u ≤ core e w u ∧ core e w u ≤ w := by
  unfold core
  split <;> exact ⟨by have := ok.1; omega,by have := ok.1; omega⟩

theorem localValue (h : j < u) (ok : contributes e w d u) (pos : 0 ≤ e) :
    |(0 : ℝ) - place p e w u j| ≤ e := by
  rw [place,if_pos (lt_of_lt_of_le h (coreBounds ok).1)]
  split <;> exact abs_le.mpr (by constructor <;> linarith)

theorem nearHit (width : 0 ≤ e ∧ e ≤ R) (far : ∀ k, 3 * R < p k)
    (near : z ≤ 2 * R) (h : |z - place p e w u j| ≤ e) :
    j < core e w u ∧ (0 ≤ z → j < u) ∧ (z < 0 → divided e w u) := by
  have lo := (abs_le.mp h).1
  have hi := (abs_le.mp h).2
  by_cases mark : j < core e w u
  · rw [place,if_pos mark] at lo hi
    refine ⟨mark,?_,?_⟩
    · intro pos
      by_cases split : divided e w u
      · rw [if_pos split] at hi
        by_contra ne
        rw [if_neg ne] at hi
        linarith [split.1]
      simpa [core,split] using mark
    intro neg
    by_contra ne
    rw [if_neg ne] at lo
    linarith
  rw [place,if_neg mark] at lo
  linarith [width.2,far (group e w u j)]

theorem farHit (width : 0 ≤ e ∧ e ≤ R) (high : 2 * R < z)
    (h : |z - place p e w u j| ≤ e) :
    core e w u ≤ j ∧ |z - p (group e w u j)| ≤ R := by
  by_cases mark : j < core e w u
  · have hi := (abs_le.mp h).2
    rw [place,if_pos mark] at hi
    split at hi
    · split at hi <;> linarith [width.1,width.2]
    linarith [width.2]
  rw [place,if_neg mark] at h
  exact ⟨Nat.le_of_not_lt mark,h.trans width.2⟩

theorem origin (ok : contributes e w d u) (width : 0 ≤ e ∧ e ≤ R) (far : ∀ k, 3 * R < p k) :
    countAt w d e (place p e w u) 0 = u := by
  have eq : sliceAt (place p e w u) (range (w+d)) 0 e = range u := by
    ext j
    constructor
    · intro hj
      exact mem_range.mpr ((nearHit width far (by linarith [width.1,width.2])
        (mem_filter.mp hj).2).2.1 le_rfl)
    intro hj
    have h := mem_range.mp hj
    have := ok.1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),localValue h ok width.1⟩
  rw [countAt,eq,card_range]

theorem attain (ok : contributes e w d u) (width : 0 ≤ e ∧ e ≤ R)
    (far : ∀ k, 3 * R < p k) :
    ∃ z, w ≤ countAt w d e (place p e w u) z := by
  by_cases split : divided e w u
  · refine ⟨-2*e,?_⟩
    apply le_trans (le_of_eq (card_range w).symm)
    apply card_le_card
    intro j hj
    have h := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [place,core,if_pos split,if_pos h,if_pos split]
    split <;> apply abs_le.mpr <;> constructor <;> linarith [width.1]
  by_cases full : u = w
  · exact ⟨0,(full.symm.trans (origin ok width far).symm).le⟩
  have small : u ≤ d := by
    by_cases zero : e = 0
    · exact (ok.2 zero).resolve_left full
    have h := ok.1
    by_contra bad
    exact split ⟨lt_of_le_of_ne width.1 (Ne.symm zero),by omega,by omega⟩
  refine ⟨p 0,?_⟩
  apply le_trans (le_of_eq (card_range w).symm)
  apply card_le_card_of_injOn (fun j => u+j)
  · intro j hj
    have h := mem_range.mp hj
    change u+j ∈ sliceAt _ _ _ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [place,core,if_neg split,if_neg (show ¬ u+j < u by omega)]
    rw [group,core,if_neg split,if_pos (show u+j < u+w by omega)]
    simpa using width.1
  intro i _ j _ he
  exact Nat.add_left_cancel he

theorem farBound (width : 0 ≤ e ∧ e ≤ R) (high : 2 * R < z)
    (sep : ∀ i j c, |c - p i| ≤ R → |c - p j| ≤ R → i = j)
    (enough : 0 < d → 0 < w) :
    countAt w d e (place p e w u) z ≤ w := by
  let s := sliceAt (place p e w u) (range (w+d)) z e
  change s.card ≤ w
  by_cases someHit : s.Nonempty
  · obtain ⟨i,hi⟩ := someHit
    have ex := (farHit width high (mem_filter.mp hi).2).2
    have same (j) (hj : j ∈ s) : core e w u ≤ j ∧ group e w u i = group e w u j := by
      obtain ⟨le,hit⟩ := farHit width high (mem_filter.mp hj).2
      exact ⟨le,sep _ _ z ex hit⟩
    by_cases zero : group e w u i = 0
    · apply le_trans _ (card_range w).le
      apply card_le_card_of_injOn (fun j => j - core e w u)
      · intro j hj
        obtain ⟨le,eq⟩ := same j hj
        rw [zero,group] at eq
        split at eq
        · exact mem_range.mpr (show j - core e w u < w by omega)
        omega
      intro j hj k hk e'
      have := (same j hj).1
      have := (same k hk).1
      dsimp only at e'
      omega
    have eq (j) (hj : j ∈ s) : group e w u i = j+1 := by
      have e' := (same j hj).2
      change group e w u i = (if j < core e w u + w then 0 else j+1) at e'
      split at e' <;> omega
    have wh := mem_range.mp (mem_filter.mp hi).1
    have ge : 1 ≤ w := by omega
    apply le_trans _ ge
    apply card_le_one.mpr
    intro j hj k hk
    exact Nat.succ.inj ((eq j hj).symm.trans (eq k hk))
  rw [not_nonempty_iff_eq_empty.mp someHit,card_empty]
  exact Nat.zero_le _

theorem row (ok : contributes e w d u) (width : 0 ≤ e ∧ e ≤ R) (far : ∀ k, 3 * R < p k)
    (sep : ∀ i j c, |c - p i| ≤ R → |c - p j| ≤ R → i = j)
    (enough : 0 < d → 0 < w) :
    peak w d e (place p e w u) := by
  have rowBound (z) : countAt w d e (place p e w u) z ≤ w := by
    by_cases near : z ≤ 2 * R
    · apply le_trans _ (card_range w).le
      apply card_le_card
      intro j hj
      exact mem_range.mpr (lt_of_lt_of_le
        (nearHit width far near (mem_filter.mp hj).2).1 (coreBounds ok).2)
    exact farBound width (lt_of_not_ge near) sep enough
  obtain ⟨z,h⟩ := attain ok width far
  exact ⟨rowBound,z,le_antisymm (rowBound z) h⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Mix
