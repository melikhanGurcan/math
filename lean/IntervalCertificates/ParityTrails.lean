import IntervalCertificates.ParityShortest
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Existence of shortest paths and feasible potentials, including
when some vertices are unreachable from the source. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

variable {w : ℝ} {ℓ : E → ℝ} {d : V → ℝ}

inductive Trail (g : Network V E) (F : Finset E) (s : V) : V → Finset E → Prop
  | refl : Trail g F s s ∅
  | step {e : E} {X : Finset E} :
      Trail g F s (g.src e) X → e ∈ F → e ∉ X → Trail g F s (g.dst e) (insert e X)

theorem trailPrefix (h : Trail g F s t X) (e : E) (m : e ∈ X) :
    ∃ Y ⊆ X, Trail g F s (g.dst e) Y := by
  induction h with
  | refl => exact (notMem_empty e m).elim
  | @step a Y old he fresh ih =>
    rcases mem_insert.mp m with rfl|u
    · exact ⟨_,Subset.refl _,Trail.step old he fresh⟩
    obtain ⟨Z,sub,tr⟩ := ih u
    exact ⟨Z,fun _ i => mem_insert_of_mem (sub i),tr⟩

theorem trailFacts (h : Trail g F s t X) (ℓ : E → ℝ) :
    X ⊆ F ∧ Cost g ℓ F s t (∑ e ∈ X, ℓ e) := by
  induction h with
  | refl => rw [sum_empty]; exact ⟨empty_subset _,.refl⟩
  | @step e Y old he fresh ih =>
    rw [sum_insert fresh,add_comm]
    exact ⟨insert_subset he ih.1,Cost.step ih.2 he⟩

theorem trailExists (h : Reach g F s t) : ∃ X, Trail g F s t X := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | @step e _ m ih =>
    obtain ⟨X,tr⟩ := ih
    by_cases a : e ∈ X
    · obtain ⟨Y,_,u⟩ := trailPrefix tr e a
      exact ⟨Y,u⟩
    · exact ⟨_,Trail.step tr m a⟩

theorem reduceCost (pos : ∀ e ∈ F, 0 ≤ ℓ e) (h : Cost g ℓ F s t w) :
    ∃ X, Trail g F s t X ∧ (∑ e ∈ X, ℓ e) ≤ w := by
  induction h with
  | refl => exact ⟨_,.refl,(sum_empty).le⟩
  | @step e r _ m ih =>
    obtain ⟨X,tr,z⟩ := ih
    by_cases a : e ∈ X
    · obtain ⟨Y,sub,u⟩ := trailPrefix tr e a
      have k : (∑ e ∈ Y, ℓ e) ≤ ∑ e ∈ X, ℓ e :=
        sum_le_sum_of_subset_of_nonneg sub (fun i h _ => pos i ((trailFacts tr ℓ).1 h))
      exact ⟨Y,u,k.trans (z.trans (le_add_of_nonneg_right (pos e m)))⟩
    · refine ⟨_,Trail.step tr m a,?_⟩
      rw [sum_insert a,add_comm]
      exact add_le_add_right z _

def Minimum (g : Network V E) (ℓ : E → ℝ) (F : Finset E) (s t : V) (w : ℝ) : Prop :=
  Cost g ℓ F s t w ∧ ∀ z, Cost g ℓ F s t z → w ≤ z

theorem minimumExists (pos : ∀ e ∈ F, 0 ≤ ℓ e) (h : Reach g F s t) :
    ∃ w, Minimum g ℓ F s t w := by
  let Y := F.powerset.filter (Trail g F s t)
  obtain ⟨X,tr⟩ := trailExists h
  have y : Y.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (trailFacts tr ℓ).1,tr⟩⟩
  obtain ⟨Z,m,lo⟩ := exists_min_image Y (fun W => ∑ e ∈ W, ℓ e) y
  refine ⟨_,(trailFacts (mem_filter.mp m).2 ℓ).2,?_⟩
  intro u c
  obtain ⟨W,trW,k⟩ := reduceCost pos c
  exact (lo W (mem_filter.mpr ⟨mem_powerset.mpr (trailFacts trW ℓ).1,trW⟩)).trans k

theorem costNonnegative (pos : ∀ e ∈ F, 0 ≤ ℓ e) (c : Cost g ℓ F s t w) :
    0 ≤ w := by
  induction c with
  | refl => exact le_rfl
  | step _ m ih => exact add_nonneg ih (pos _ m)

theorem minimumPotential (pos : ∀ e ∈ F, 0 ≤ ℓ e) (h : Minimum g ℓ F s t w) :
    ∃ d, Potential g F ℓ d ∧ d t - d s = w := by
  have bound (v : V) : ∃ a, a ≤ w ∧ (a = w ∨ Cost g ℓ F s v a) ∧
      ∀ u, Cost g ℓ F s v u → a ≤ u := by
    by_cases r : Reach g F s v
    · obtain ⟨u,c,lo⟩ := minimumExists pos r
      rcases le_total w u with z|z
      · exact ⟨w,le_rfl,.inl rfl,fun b k => z.trans (lo b k)⟩
      · exact ⟨u,z,.inr c,lo⟩
    · refine ⟨w,le_rfl,.inl rfl,?_⟩
      intro b k
      exfalso
      apply r
      clear r
      induction k with
      | refl => exact .refl
      | step _ m ih => exact Reach.step ih m
  choose d a b c using bound
  refine ⟨d,⟨?_⟩,?_⟩
  · intro e m
    rcases b (g.src e) with z|z
    · linarith only [z,a (g.dst e),pos e m]
    · linarith only [c (g.dst e) _ (Cost.step z m)]
  · have t0 : d t = w := by
      rcases b t with q|q
      · exact q
      · exact le_antisymm (a t) (h.2 _ q)
    have s0 : d s = 0 := by
      apply le_antisymm (c s 0 .refl)
      rcases b s with q|q
      · rw [q]; exact costNonnegative pos h.1
      · exact costNonnegative pos q
    rw [t0,s0,sub_zero]

end
end IntervalCertificates.PathParity
