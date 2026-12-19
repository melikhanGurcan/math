import IntervalCertificates.ParityTrails

/- From a finite network alone, count nonempty shortest-path unions.
No distance function, path or path cover is part of the input. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

variable {w : ℝ} {ℓ : E → ℝ}

structure Conditions (g : Network V E) (F : Finset E) (I : Finset V)
    (s t : V) (ℓ : E → ℝ) : Prop where
  distinct : s ≠ t
  outsideS : s ∉ I
  outsideT : t ∉ I
  start : ∀ e ∈ F, g.src e = s ∨ g.src e ∈ I
  stop : ∀ e ∈ F, g.dst e = t ∨ g.dst e ∈ I
  pos : ∀ e ∈ F, 0 < ℓ e

def shortestUnions (g : Network V E) (ℓ : E → ℝ) (F : Finset E) (s t : V) :=
  (F.powerset.filter fun X =>
    ∃ w, Minimum g ℓ F s t w ∧ Attained g ℓ s t w X).erase ∅

theorem routeOfCost (c : Cost g ℓ F s t w) : Reach g F s t := by
  induction c with
  | refl => exact .refl
  | step _ m ih => exact Reach.step ih m

theorem noRoute (ℓ : E → ℝ) (h : ¬ Reach g F s t) : shortestUnions g ℓ F s t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X m
  obtain ⟨a,z,_⟩ := (mem_filter.mp (mem_erase.mp m).2).2
  exact h (routeOfCost z.1)

theorem atMinimum (h : Minimum g ℓ F s t w) : shortestUnions g ℓ F s t =
    families g ℓ F s t w := by
  unfold shortestUnions families
  congr 1
  ext X
  simp only [mem_filter]
  refine and_congr_right fun _ => ⟨?_,fun z => ⟨w,h,z⟩⟩
  rintro ⟨a,k,r⟩
  rwa [← le_antisymm (k.2 _ h.1) (h.2 _ k.1)]

theorem networkSum (h : Conditions g F I s t ℓ) (r : Reach g F s t) :
    (∑ X ∈ shortestUnions g ℓ F s t, (-1 : ℤ)^degree g I X) = -1 := by
  have pos : ∀ e ∈ F, 0 ≤ ℓ e := fun e m => (h.pos e m).le
  obtain ⟨u,k⟩ := minimumExists pos r
  obtain ⟨d,z,eq⟩ := minimumPotential pos k
  have a : Positive g F I s t ℓ d := ⟨z,h.outsideS,h.outsideT,h.start,h.stop,h.pos⟩
  rw [atMinimum k,← eq]
  exact shortestSum a h.distinct (eq.symm ▸ k.1)

theorem networkSplit (h : Conditions g F I s t ℓ) (r : Reach g F s t) :
    let L := shortestUnions g ℓ F s t
    (L.filter (fun X => Odd (degree g I X))).card =
    (L.filter (fun X => Even (degree g I X))).card + 1 :=
  splitSigns _ (networkSum h r)

theorem networkOdd (h : Conditions g F I s t ℓ) (r : Reach g F s t) :
    Odd (shortestUnions g ℓ F s t).card := oddOfSigned _ (networkSum h r)

theorem oddIff (h : Conditions g F I s t ℓ) :
    Odd (shortestUnions g ℓ F s t).card ↔ Reach g F s t := by
  refine ⟨fun a => ?_,networkOdd h⟩
  by_contra n
  rw [noRoute ℓ n,card_empty] at a
  obtain ⟨k,e⟩ := a
  omega

end
end IntervalCertificates.PathParity
