import Mathlib.Data.Nat.Choose.Sum

/- Distinct edge labels can have the same endpoints. Neither the
vertex type nor the edge type needs to be finite. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

structure Network (V E : Type) where
  src : E → V
  dst : E → V

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

inductive Reach (g : Network V E) (F : Finset E) (s : V) : V → Prop
  | refl : Reach g F s s
  | step {e : E} : Reach g F s (g.src e) → e ∈ F → Reach g F s (g.dst e)

def Incident (a : E → V) (X : Finset E) (v : V) : Prop :=
  ∃ e ∈ X, a e = v

def Balanced (g : Network V E) (I : Finset V) (X : Finset E) : Prop :=
  ∀ v ∈ I, Incident g.dst X v ↔ Incident g.src X v

/-- At every internal vertex forbid either its incoming or its outgoing
edges. Some edge survives every such assignment. -/
def Live (g : Network V E) (F : Finset E) (I : Finset V) : Prop :=
  ∀ P : V → Prop, ∃ e ∈ F,
    (g.src e ∈ I → ¬ P (g.src e)) ∧ (g.dst e ∈ I → P (g.dst e))

def excludeAt (a : E → V) (F : Finset E) (v : V) := F.filter fun e => a e ≠ v

theorem routeLive (hs : s ∉ I) (ht : t ∉ I) (ne : s ≠ t) (h : Reach g F s t) :
    Live g F I := by
  intro P
  by_contra blocked
  have walk {u : V} (r : Reach g F s u) : u = s ∨ u ∈ I ∧ ¬ P u := by
    induction r with
    | refl => exact Or.inl rfl
    | @step e _ _ ih =>
      have a : g.src e ∈ I → ¬ P (g.src e) := by
        rcases ih with z|⟨_,b⟩
        · exact fun m => (hs (z ▸ m)).elim
        · exact fun _ => b
      have b : ¬ (g.dst e ∈ I → P (g.dst e)) :=
        fun c => blocked ⟨e,by assumption,a,c⟩
      exact Or.inr (Classical.not_imp.mp b)
  exact (walk h).elim (fun z => ne z.symm) (fun z => ht z.1)

theorem liveDst (hv : v ∉ I) (h : Live g F (insert v I)) :
    Live g (excludeAt g.dst F v) I := by
  intro P
  obtain ⟨e,he,a,b⟩ := h fun u => u ≠ v ∧ P u
  have z : g.dst e ≠ v := fun p => (b (mem_insert.mpr (.inl p))).1 p
  refine ⟨e,mem_filter.mpr ⟨he,z⟩,?_,fun m => (b (mem_insert_of_mem m)).2⟩
  exact fun m p => a (mem_insert_of_mem m) ⟨fun q => hv (q ▸ m),p⟩

theorem liveSrc (hv : v ∉ I) (h : Live g F (insert v I)) :
    Live g (excludeAt g.src F v) I := by
  intro P
  obtain ⟨e,he,a,b⟩ := h fun u => u = v ∨ P u
  have z : g.src e ≠ v := fun p => a (mem_insert.mpr (.inl p)) (.inl p)
  refine ⟨e,mem_filter.mpr ⟨he,z⟩,fun m p => a (mem_insert_of_mem m) (.inr p),?_⟩
  exact fun m => (b (mem_insert_of_mem m)).resolve_left (fun q => hv (q ▸ m))

theorem liveDrop (h : Live g F (insert v I)) : Live g F I := by
  intro P
  obtain ⟨e,he,a,b⟩ := h P
  exact ⟨e,he,fun m => a (mem_insert_of_mem m),fun m => b (mem_insert_of_mem m)⟩

theorem excludeAtSubsets (a : E → V) (F : Finset E) (v : V) :
    F.powerset.filter (fun X => ¬ Incident a X v) = (excludeAt a F v).powerset := by
  ext X
  rw [mem_filter,mem_powerset,mem_powerset]
  constructor
  · rintro ⟨sub,no⟩ e he
    exact mem_filter.mpr ⟨sub he,fun eq => no ⟨e,he,eq⟩⟩
  · intro h
    exact ⟨fun _ m => (mem_filter.mp (h m)).1,fun ⟨_,m,e⟩ => (mem_filter.mp (h m)).2 e⟩

end
end IntervalCertificates.PathParity
