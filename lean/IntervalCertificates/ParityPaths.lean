import IntervalCertificates.ParityCount
import Mathlib.Data.Finset.Max

/- In a network with an increasing potential, a locally balanced set
of edges is exactly a union of paths. Empty unions are permitted. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

def reverse (g : Network V E) : Network V E := ⟨g.dst,g.src⟩

theorem concat (a : Reach g X s v) (b : Reach g X v t) : Reach g X s t := by
  induction b with
  | refl => exact a
  | step _ e ih => exact Reach.step ih e

theorem reversal (h : Reach g X s t) : Reach (reverse g) X t s := by
  induction h with
  | refl => exact .refl
  | @step e _ m ih => exact concat (Reach.step (g:=reverse g) (e:=e) Reach.refl m) ih

theorem finalEdge (ne : s ≠ t) (h : Reach g X s t) : Incident g.dst X t := by
  cases h with
  | refl => exact (ne rfl).elim
  | @step e _ m => exact ⟨e,m,rfl⟩

/-- Each selected edge extends on both sides using only selected edges. -/
def Covered (g : Network V E) (s t : V) (X : Finset E) : Prop :=
  ∀ e ∈ X, Reach g X s (g.src e) ∧ Reach g X (g.dst e) t

def unions (g : Network V E) (F : Finset E) (s t : V) :=
  (F.powerset.filter (Covered g s t)).erase ∅

theorem coverBalanced (hs : s ∉ I) (ht : t ∉ I) (h : Covered g s t X) :
    Balanced g I X := by
  intro v m
  constructor
  · rintro ⟨e,he,rfl⟩
    exact finalEdge (g:=reverse g) (s:=t) (fun z => ht (z.symm ▸ m)) (reversal (h e he).2)
  · rintro ⟨e,he,rfl⟩
    exact finalEdge (s:=s) (fun z => hs (z.symm ▸ m)) (h e he).1

variable {R : Type} [LinearOrder R] {p : V → R}

/-- The two terminals are the only vertices allowed to start or end
a path without satisfying local balance. -/
structure Forward (g : Network V E) (F : Finset E) (I : Finset V) (s t : V) (p : V → R) : Prop where
  outsideS : s ∉ I
  outsideT : t ∉ I
  start : ∀ e ∈ F, g.src e = s ∨ g.src e ∈ I
  stop : ∀ e ∈ F, g.dst e = t ∨ g.dst e ∈ I
  increase : ∀ e ∈ F, p (g.src e) < p (g.dst e)

theorem reverseForward (h : Forward g F I s t p) :
    Forward (reverse g) F I t s (fun u => OrderDual.toDual (p u)) :=
  ⟨h.outsideT,h.outsideS,h.stop,h.start,h.increase⟩

theorem toSource (h : Forward g F I s t p) (sub : X ⊆ F) (bal : Balanced g I X) :
    ∀ e ∈ X, Reach g X s (g.src e) := by
  intro e he
  by_contra bad
  let Y := X.filter fun a => ¬ Reach g X s (g.src a)
  have hy : Y.Nonempty := ⟨e,mem_filter.mpr ⟨he,bad⟩⟩
  obtain ⟨a,ha,lo⟩ := exists_min_image Y (fun i => p (g.src i)) hy
  obtain ⟨m,nr⟩ := mem_filter.mp ha
  rcases h.start a (sub m) with z|i
  · apply nr
    rw [z]
    exact .refl
  obtain ⟨b,u,d⟩ := (bal (g.src a) i).mpr ⟨a,m,rfl⟩
  have yb : b ∈ Y := by
    refine mem_filter.mpr ⟨u,fun r => nr ?_⟩
    rw [← d]
    exact Reach.step r u
  have j := h.increase b (sub u)
  rw [d] at j
  exact (not_le_of_gt j) (lo b yb)

theorem coveredIff (h : Forward g F I s t p) (sub : X ⊆ F) :
    Covered g s t X ↔ Balanced g I X := by
  refine ⟨coverBalanced h.outsideS h.outsideT,?_⟩
  intro b e he
  have br : Balanced (reverse g) I X := fun v i => (b v i).symm
  exact ⟨toSource h sub b e he,reversal (toSource (reverseForward h) sub br e he)⟩

theorem unionsEq (h : Forward g F I s t p) :
    unions g F s t = (selections g F I).erase ∅ := by
  unfold unions selections
  congr 1
  ext X
  simp only [mem_filter,mem_powerset]
  exact and_congr_right fun sub => coveredIff h sub

theorem signedUnions (h : Forward g F I s t p) (ne : s ≠ t) (r : Reach g F s t) :
    (∑ X ∈ unions g F s t, (-1 : ℤ)^degree g I X) = -1 := by
  rw [unionsEq h]
  exact signedNonempty (routeLive h.outsideS h.outsideT ne r)

theorem oddUnions (h : Forward g F I s t p) (ne : s ≠ t) (r : Reach g F s t) :
    Odd (unions g F s t).card := oddOfSigned _ (signedUnions h ne r)

end
end IntervalCertificates.PathParity
