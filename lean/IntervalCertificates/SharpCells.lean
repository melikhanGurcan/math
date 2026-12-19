import IntervalCertificates.LocalCells
import IntervalCertificates.SeparateCells

namespace IntervalCertificates.Pentagons
noncomputable section
variable {m : ℕ} {i : Fin m} {x y : ℝ}

/-- This single environment already separates every pair of distinct cells. -/
theorem sharpCoordinate :
    SameSupports (singleSlope i x) (singleSlope i y) ↔ SameCell (i.val + 1 < m) x y := by
  refine ⟨cellNecessary,fun h => cellSuffices (fun j => ?_)⟩
  by_cases e : j = i
  · subst j
    simpa [singleSlope] using h
  · simpa [singleSlope,e] using cellRefl (j.val+1 < m) 2

/-- The equivalence is uniform over the other coordinates. It does not assert
    that two distinct product cells always give different support families. -/
theorem allEnvironments :
    (∀ s : Fin m → ℝ, SameSupports (fun j => if j = i then x else s j)
      (fun j => if j = i then y else s j)) ↔ SameCell (i.val+1 < m) x y := by
  refine ⟨fun h => sharpCoordinate.mp (h (fun _ => 2)),fun h s => cellSuffices (fun j => ?_)⟩
  by_cases e : j = i
  · subst j
    simpa using h
  · simpa [e] using cellRefl (j.val+1 < m) (s j)
end
end IntervalCertificates.Pentagons
