import IntervalCertificates.PairedExchanges

/- In these small tables every second is eligible. With fixed scores, the
   centered sum over positions assigned to the first class is the margin.
   A split takes the prefix of one labeling and the suffix of another. -/
namespace IntervalCertificates.Acoustic.Paired.Split

theorem centered (sumFirst sumSecond n m : ℤ) :
    (n+m)*sumFirst - n*(sumFirst+sumSecond) = m*sumFirst - n*sumSecond := by
  ring

def useScore (x : ℤ) (f : Bool) : ℤ := if f then x else 0

theorem two (x y : ℤ) (a b d e : Bool)
    (u : 0 < useScore x a + useScore y b)
    (v : 0 < useScore x d + useScore y e)
    (valid : a ≠ e) : 0 < useScore x a + useScore y e := by
  cases a <;> cases e <;> cases b <;> cases d <;>
    simp [useScore] at * <;> omega

/-- Keep one flag from one labeling, the other two from another. By
    reordering positions this covers either interior split of three. -/
theorem three (x y z : ℤ) (a b c d e f : Bool) (s : x+y+z = 0)
    (u : 0 < useScore x a + useScore y b + useScore z c)
    (v : 0 < useScore x d + useScore y e + useScore z f)
    (valid : a ≠ e ∨ e ≠ f) : 0 < useScore x a + useScore y e + useScore z f := by
  cases a <;> cases e <;> cases f <;> cases b <;> cases c <;> cases d <;>
    simp [useScore] at * <;> omega

/-- Scores −1,−1,0,1. At a split after one position the two assignments
    OSOO and SOSO give OOSO. The three margins are 3, 2 and −1. -/
theorem four :
    margin ⟨1,1,1⟩ ⟨0,0,1⟩ = 3 ∧
    margin ⟨1,0,1⟩ ⟨0,1,1⟩ = 2 ∧
    margin ⟨1,0,2⟩ ⟨0,1,0⟩ = -1 := by decide

end IntervalCertificates.Acoustic.Paired.Split
