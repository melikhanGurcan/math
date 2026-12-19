import IntervalCertificates.ParityPaths
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Positive lengths on a network with cycles. A feasible potential
certifies a lower bound. Attaining that bound forces a tight path. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

variable {w p : ℝ} {ℓ : E → ℝ} {d : V → ℝ}

inductive Cost (g : Network V E) (ℓ : E → ℝ) (X : Finset E) (s : V) : V → ℝ → Prop
  | refl : Cost g ℓ X s s 0
  | step {e : E} {r : ℝ} :
      Cost g ℓ X s (g.src e) r → e ∈ X → Cost g ℓ X s (g.dst e) (r + ℓ e)

def tight (g : Network V E) (ℓ : E → ℝ) (d : V → ℝ) (F : Finset E) :=
  F.filter fun e => d (g.dst e) - d (g.src e) = ℓ e

structure Potential (g : Network V E) (F : Finset E) (ℓ : E → ℝ) (d : V → ℝ) : Prop where
  lower : ∀ e ∈ F, d (g.dst e) - d (g.src e) ≤ ℓ e

structure Positive (g : Network V E) (F : Finset E) (I : Finset V)
    (s t : V) (ℓ : E → ℝ) (d : V → ℝ) : Prop extends Potential g F ℓ d where
  outsideS : s ∉ I
  outsideT : t ∉ I
  start : ∀ e ∈ F, g.src e = s ∨ g.src e ∈ I
  stop : ∀ e ∈ F, g.dst e = t ∨ g.dst e ∈ I
  pos : ∀ e ∈ F, 0 < ℓ e

theorem tightForward (h : Positive g F I s t ℓ d) :
    Forward g (tight g ℓ d F) I s t d := by
  refine ⟨h.outsideS,h.outsideT,fun e m => h.start e (mem_filter.mp m).1,
    fun e m => h.stop e (mem_filter.mp m).1,?_⟩
  intro e m
  obtain ⟨u,z⟩ := mem_filter.mp m
  exact sub_pos.mp (z.symm ▸ h.pos e u : 0 < d (g.dst e) - d (g.src e))

theorem lowerBound (h : Potential g F ℓ d) (sub : X ⊆ F) (c : Cost g ℓ X s t w) :
    d t - d s ≤ w := by
  induction c with
  | refl => exact (sub_self _).le
  | @step e r _ m ih => linarith only [ih,h.lower e (sub m)]

theorem equalityPath (h : Potential g F ℓ d) (sub : X ⊆ F)
    (c : Cost g ℓ X s t w) (eq : w = d t - d s) :
    Reach g (tight g ℓ d X) s t := by
  induction c with
  | refl => exact .refl
  | @step e r u m ih =>
    have a := lowerBound h sub u
    have b := h.lower e (sub m)
    exact Reach.step (ih (by linarith only [eq,a,b]))
      (mem_filter.mpr ⟨m,by linarith only [eq,a,b]⟩)

theorem tightCost (h : Reach g (tight g ℓ d X) s t) : Cost g ℓ X s t (d t - d s) := by
  induction h with
  | refl => rw [sub_self]; exact .refl
  | @step e _ m ih =>
    obtain ⟨u,z⟩ := mem_filter.mp m
    rw [show d (g.dst e) - d s = d (g.src e) - d s + ℓ e by linarith only [z]]
    exact Cost.step ih u

/-- For each selected edge, an attaining route contains that edge and
uses only labels in the selection. The two costs are for the prefix
and suffix around the distinguished edge. -/
def Attained (g : Network V E) (ℓ : E → ℝ) (s t : V) (w : ℝ) (X : Finset E) : Prop :=
  ∀ e ∈ X, ∃ a b, Cost g ℓ X s (g.src e) a ∧ Cost g ℓ X (g.dst e) t b ∧
    a + ℓ e + b = w

def families (g : Network V E) (ℓ : E → ℝ) (F : Finset E) (s t : V) (w : ℝ) :=
  (F.powerset.filter (Attained g ℓ s t w)).erase ∅

theorem attainedIff (h : Potential g F ℓ d) :
    X ⊆ F ∧ Attained g ℓ s t (d t - d s) X ↔
      X ⊆ tight g ℓ d F ∧ Covered g s t X := by
  constructor
  · rintro ⟨sub,z⟩
    have step (e : E) (m : e ∈ X) : e ∈ tight g ℓ d F ∧
        Reach g (tight g ℓ d X) s (g.src e) ∧ Reach g (tight g ℓ d X) (g.dst e) t := by
      obtain ⟨a,b,u,v,eq⟩ := z e m
      have l := lowerBound h sub u
      have r := lowerBound h sub v
      have i := h.lower e (sub m)
      refine ⟨mem_filter.mpr ⟨sub m,?_⟩,equalityPath h sub u ?_,equalityPath h sub v ?_⟩ <;>
        linarith only [eq,l,r,i]
    have eq : tight g ℓ d X = X := by
      ext e
      exact mem_filter.trans ⟨And.left,fun m => ⟨m,(mem_filter.mp (step e m).1).2⟩⟩
    exact ⟨fun e m => (step e m).1,fun e m => by simpa only [eq] using (step e m).2⟩
  · rintro ⟨sub,co⟩
    have eq : tight g ℓ d X = X := by
      ext e
      exact mem_filter.trans ⟨And.left,fun m => ⟨m,(mem_filter.mp (sub m)).2⟩⟩
    refine ⟨fun e m => (mem_filter.mp (sub m)).1,?_⟩
    intro e m
    refine ⟨d (g.src e) - d s,d t - d (g.dst e),tightCost ?_,tightCost ?_,?_⟩
    · rw [eq]; exact (co e m).1
    · rw [eq]; exact (co e m).2
    · linarith only [(mem_filter.mp (sub m)).2]

theorem familiesEq (h : Potential g F ℓ d) (s t : V) :
    families g ℓ F s t (d t - d s) = unions g (tight g ℓ d F) s t := by
  unfold families unions
  congr 1
  ext X
  simp only [mem_filter,mem_powerset]
  exact attainedIff h

theorem shortestSum (h : Positive g F I s t ℓ d) (ne : s ≠ t)
    (c : Cost g ℓ F s t (d t - d s)) :
    (∑ X ∈ families g ℓ F s t (d t - d s), (-1 : ℤ)^degree g I X) = -1 := by
  rw [familiesEq h.toPotential]
  exact signedUnions (tightForward h) ne (equalityPath h.toPotential (Subset.refl _) c rfl)

theorem shortestOdd (h : Positive g F I s t ℓ d) (ne : s ≠ t)
    (c : Cost g ℓ F s t (d t - d s)) :
    Odd (families g ℓ F s t (d t - d s)).card := oddOfSigned _ (shortestSum h ne c)

theorem shortestSplit (h : Positive g F I s t ℓ d) (ne : s ≠ t)
    (c : Cost g ℓ F s t (d t - d s)) :
    let L := families g ℓ F s t (d t - d s)
    (L.filter (fun X => Odd (degree g I X))).card =
    (L.filter (fun X => Even (degree g I X))).card + 1 :=
  splitSigns _ (shortestSum h ne c)

end
end IntervalCertificates.PathParity
