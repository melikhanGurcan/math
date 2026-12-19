import IntervalCertificates.AutomatonPaths
import IntervalCertificates.ReverseSweep

namespace IntervalCertificates.Pentagons.Projection
open Automaton Finset
noncomputable section
variable {m : ℕ}

/-- Counts of strictly positive extra weights in a family of real certificates. -/
def counts (P : Weights m → Prop) (n : ℕ) : Prop :=
  ∃ u, P u ∧ (univ.filter fun i => 0 < u (E i)).card = n

theorem routes (t : Fin m → ℝ) :
    counts (NormalAt t) = fun n => ∃ i, route (digit ∘ t) i n := by
  funext n
  apply propext
  rw [counts,projectionPathIff]
  constructor
  · rintro ⟨p,b,h,f,k⟩
    exact ⟨_,p,b,h,f,rfl,k⟩
  · rintro ⟨_,p,b,h,f,_,k⟩
    exact ⟨p,b,h,f,k⟩

theorem smaller {t : Fin m → ℝ} {k : ℕ} (h : counts (NormalAt t) k) :
    ∃ n, counts (IrredAt t) n ∧ n ≤ k := by
  obtain ⟨u,f,rfl⟩ := h
  obtain ⟨r,hr⟩ := normalRowsNonemptyAt f
  obtain ⟨v,g,_,s⟩ := irreducibleContainingAt f hr
  refine ⟨_, ⟨v,g,rfl⟩,card_le_card ?_⟩
  intro i hi
  have h : E i ∈ rows v := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (s h)).2⟩

theorem minimalCount {t : Fin m → ℝ} {n : ℕ} :
    Least (counts (NormalAt t)) n ↔ Least (counts (IrredAt t)) n := by
  have sub : ∀ k, counts (IrredAt t) k → counts (NormalAt t) k :=
    fun _ ⟨u,h,r⟩ => ⟨u,h.1,r⟩
  constructor
  · rintro ⟨h,d⟩
    obtain ⟨k,f,hk⟩ := smaller h
    exact ⟨(le_antisymm hk (d _ (sub _ f))) ▸ f, fun k e => d k (sub _ e)⟩
  · rintro ⟨h,d⟩
    refine ⟨sub _ h, fun k f => ?_⟩
    obtain ⟨i,e,l⟩ := smaller f
    exact (d _ e).trans l

/-- At every length at least one real family attains the bound, and no
    nonempty family has a larger minimum. The same holds on minimal supports. -/
theorem realWorst (m : ℕ) :
    let W := 2*(m/4) + if m % 4 = 3 then 1 else 0
    (∀ t : Fin m → ℝ, (∃ u, NormalAt t u) →
      ∃ k, Least (counts (NormalAt t)) k ∧ Least (counts (IrredAt t)) k ∧ k ≤ W) ∧
    (∃ t : Fin m → ℝ, Least (counts (NormalAt t)) W ∧ Least (counts (IrredAt t)) W) := by
  dsimp only
  rw [← worst]
  constructor
  · rintro t ⟨u,h⟩
    have c : counts (NormalAt t) (univ.filter fun i => 0 < u (E i)).card := ⟨u,h,rfl⟩
    rw [routes] at c
    obtain ⟨i,r⟩ := c
    obtain ⟨k,f,d⟩ := (sharpPathBound m).1 (digit ∘ t) ⟨i,_,r⟩
    rw [← routes] at f
    exact ⟨k,f,minimalCount.mp f,d⟩
  · obtain ⟨w,f⟩ := (sharpPathBound m).2
    have e : Least (counts (NormalAt (slope ∘ w))) (values m 1) := by
      rw [routes,realized]
      exact f
    exact ⟨_,e,minimalCount.mp e⟩

/-- The exact length threshold for forcing a minimum of at least k. -/
theorem realThreshold (m k : ℕ) :
    (∃ (t : Fin m → ℝ) (n : ℕ), Least (counts (NormalAt t)) n ∧
      Least (counts (IrredAt t)) n ∧ k ≤ n) ↔ 2*k + k%2 ≤ m := by
  obtain ⟨upper,⟨s,hs,is'⟩⟩ := realWorst m
  rw [← threshold, worst]
  constructor
  · rintro ⟨t,n,h,_,e⟩
    obtain ⟨u,w,_⟩ := h.1
    obtain ⟨_,z,_,l⟩ := upper t ⟨u,w⟩
    exact e.trans ((h.2 _ z.1).trans l)
  · exact fun h => ⟨s,_,hs,is',h⟩

end
end IntervalCertificates.Pentagons.Projection
