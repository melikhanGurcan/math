import IntervalCertificates.GroupAnchoredCost

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget

/-- Minimality for failure caused by old sites alone. A shortage of
    reserved slots has no such lower bound. -/
theorem leastObstruction {n N M D F h : ℕ} {a : Isolated.Group}
    (gr : Graph n a) (total : a.m ≤ M)
    (d : D+1 ≤ M) (t : 2 ≤ N-F-D) (bad : ¬Stable N M D F h a) :
    1 ≤ D ∧ 2 ≤ M ∧ 3 ≤ n ∧ 3 ≤ N := by
  have large : M < a.m+D := by
    by_contra z
    exact bad (fun _ y => False.elim (z y))
  have three : 3 ≤ n := by
    by_contra ne
    have u := (simpleCost gr).trans (pairsMono ((graphValid gr).1.trans (show n ≤ 2 by omega)))
    have : pairs 2 = 1 := rfl
    omega
  omega

/-- At the minimum, the two-edge graph blocks every positive addition,
    but a redesign with three single-edge groups accepts exactly two. -/
theorem twoSites :
    Graph 3 ⟨2,3,1⟩ ∧ (∀ q, Fits 3 2 1 0 ⟨2,3,1⟩ q ↔ q = 2) ∧
    (∀ h, 0 < h → ¬Stable 3 2 1 0 h ⟨2,3,1⟩) ∧
    Realized 3 3 3 1 0 3 (fun q => q = 2) := by
  refine ⟨forest (t:=3) (k:=2) (by decide) (by decide) (by decide),?_,?_,?_⟩
  · intro q
    simp only [interval,start]
    omega
  · intro h hp
    simp only [Stable,start]
    omega
  refine ⟨fun _ => ⟨1,2,1⟩,fun _ _ => forest (t:=2) (k:=1) (by decide) (by decide) (by decide),
    by simp,?_⟩
  intro q
  constructor
  · rintro ⟨_,_,z⟩
    simp only [interval,start] at z
    omega
  rintro rfl
  exact ⟨0,by decide,interval.mpr (by decide)⟩

/-- A star unseen at cap eight or nine can force ten. -/
theorem delayed :
    Graph 6 ⟨3,6,3⟩ ∧ Graph 6 ⟨5,6,1⟩ ∧
    (∀ s q, 8 ≤ s →
      ((Fits 11 s 5 0 ⟨3,6,3⟩ q ∨ Fits 11 s 5 0 ⟨5,6,1⟩ q) ↔
        q = 8 ∨ (q = 10 ∧ 10 ≤ s))) ∧
    (∀ h, Stable 11 8 5 0 h ⟨5,6,1⟩ ↔ h ≤ 1) := by
  refine ⟨forest (t:=6) (k:=3) (by decide) (by decide) (by decide),
    forest (t:=6) (k:=5) (by decide) (by decide) (by decide),?_,?_⟩
  · intro s q _
    simp only [interval,start]
    omega
  intro h
  simp only [Stable,start]
  omega

theorem extraSlot : spare 4 4 0 = 3 ∧ premium (3-2) 1 (spare 4 4 0) = 1 := by
  decide

end IntervalCertificates.Acoustic.Capacity.Anchored
