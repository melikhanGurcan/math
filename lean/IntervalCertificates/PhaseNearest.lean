import IntervalCertificates.PhaseBounds

/- Realize the rounding specification without an external rounding oracle.
   We only need an integer bound for each real and a search in the
   resulting interval. -/
namespace IntervalCertificates.Acoustic.Phase

theorem integerBox (x : ℝ) : ∃ n : ℕ, |x| ≤ (n : ℝ) := by
  induction x using Real.ind_mk with
  | _ a =>
    obtain ⟨r,h⟩ := a.bounded
    have pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) (h 0)
    have one : (1 : ℚ) ≤ r.den := by exact_mod_cast r.den_pos
    have hi : r ≤ (r.num : ℚ) := by
      have mul := mul_le_mul_of_nonneg_left one pos.le
      have eq : r * r.den = (r.num : ℚ) :=
        (eq_div_iff (by linarith : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r).symm
      linarith
    have up : (r.num : ℚ) ≤ r.num.toNat := by
      exact_mod_cast (show r.num ≤ (r.num.toNat : ℤ) by omega)
    refine ⟨r.num.toNat,?_⟩
    rw [← sub_zero (Real.mk a)]
    apply Real.mk_near_of_forall_near
    refine ⟨0,fun i _ => ?_⟩
    rw [sub_zero]
    exact_mod_cast (h i).le.trans (hi.trans up)

def Choice (x : ℝ) (i : ℤ) : Prop :=
  |(i : ℝ)-x| ≤ 1/2 ∧ (|(i : ℝ)-x| = 1/2 → ∃ n : ℤ, i = n+n)

theorem nearestPoint (x : ℝ) : ∃ i, Choice x i := by
  classical
  obtain ⟨n,u⟩ := integerBox x
  have box := abs_le.mp u
  have ex : ∃ j : ℕ, x ≤ (j : ℝ) - n + 1/2 := by
    refine ⟨n+n,?_⟩
    push_cast
    linarith
  let j := Nat.find ex
  have high : x ≤ (j : ℝ) - n + 1/2 := Nat.find_spec ex
  have low : (j : ℝ) - n - 1/2 < x := by
    by_cases z : j = 0
    · rw [z,Nat.cast_zero]
      linarith
    by_contra! bad
    have val : ((j-1 : ℕ) : ℝ) = (j : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have le : j ≤ j-1 := Nat.find_min' ex (m:=j-1) (by rw [val];linarith)
    omega
  let i : ℤ := (j : ℤ) - n
  have eq : (i : ℝ) = (j : ℝ) - n := by simp [i]
  by_cases tie : x = (i : ℝ) + 1/2
  · by_cases even : ∃ l : ℤ, i = l+l
    · exact ⟨i,abs_le.mpr ⟨by linarith,by linarith⟩,fun _ => even⟩
    have odd : i+1 = (i/2+1)+(i/2+1) := by
      have a : i ≠ (i/2)+(i/2) := fun h => even ⟨_,h⟩
      omega
    refine ⟨i+1,abs_le.mpr ?_,fun _ => ⟨_,odd⟩⟩
    push_cast
    constructor <;> linarith
  · have strict : |(i : ℝ)-x| < 1/2 := by
      have smaller : x < (i:ℝ)+1/2 := lt_of_le_of_ne (by linarith) tie
      apply abs_lt.mpr
      constructor <;> linarith
    exact ⟨i,strict.le,fun a => False.elim (strict.ne a)⟩

theorem uniquePoint {x : ℝ} {i j : ℤ} (f : Choice x i) (g : Choice x j) : i = j := by
  have a := abs_le.mp f.1
  have b := abs_le.mp g.1
  have l : i ≤ j + 1 := by exact_mod_cast (show (i:ℝ) ≤ j + 1 by linarith)
  have r : j ≤ i + 1 := by exact_mod_cast (show (j:ℝ) ≤ i + 1 by linarith)
  by_contra ne
  have ei : |(i:ℝ)-x| = 1/2 ∧ |(j:ℝ)-x| = 1/2 := by
    rcases (show i = j+1 ∨ j = i+1 by omega) with e|e
    · have eq : (i:ℝ) = j+1 := by exact_mod_cast e
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ i-x), abs_of_nonpos (by linarith : (j:ℝ)-x ≤ 0)]
      constructor <;> linarith
    · have eq : (j:ℝ) = i+1 := by exact_mod_cast e
      rw [abs_of_nonpos (by linarith : (i:ℝ)-x ≤ 0), abs_of_nonneg (by linarith : (0:ℝ) ≤ j-x)]
      constructor <;> linarith
  obtain ⟨u,hu⟩ := f.2 ei.1
  obtain ⟨v,hv⟩ := g.2 ei.2
  omega

theorem uniqueNearest : ∃! Q : ℝ → ℤ, Nearest Q := by
  choose Q g using nearestPoint
  refine ⟨Q,⟨fun x => (g x).1,fun x => (g x).2⟩,?_⟩
  intro R h
  funext x
  exact uniquePoint ⟨h.err x,h.tie x⟩ (g x)

end IntervalCertificates.Acoustic.Phase
