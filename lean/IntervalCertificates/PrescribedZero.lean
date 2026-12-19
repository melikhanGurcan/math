import IntervalCertificates.PrescribedProjection

namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton Finset
noncomputable section
variable {m n : ℕ} {t : Fin m → ℝ}

theorem oneMinimal (h : counts (NormalAt t) 1) : counts (IrredAt t) 1 := by
  obtain ⟨u,hu,c⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => 0 < u (E i)).card by rw [c]; decide)
  have e : E i ∈ rows u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  obtain ⟨v,hv,r,s⟩ := irreducibleContainingAt hu e
  have small : (univ.filter fun j => 0 < v (E j)) ⊆ (univ.filter fun j => 0 < u (E j)) := by
    intro j hj
    have z : E j ∈ rows v := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (s z)).2⟩
  have b := card_le_card small
  have p : 0 < (univ.filter fun j => 0 < v (E j)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp r).2⟩⟩
  exact ⟨v,hv,by omega⟩

theorem countBound (h : counts (NormalAt t) n) : n ≤ m := by
  obtain ⟨u,_,rfl⟩ := h
  simpa using card_le_univ (univ.filter fun j => 0 < u (E j))

theorem silentCollapse : ∀ a i j, stepB a i false j = true →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5) := by
  decide +kernel

theorem silentStart {w : Word m} {i : Fin 6} (h : route w i 0) : i ≠ 0 := by
  induction m generalizing i with
  | zero => exact ((zeroRoute ..).mp h).1
  | succ m ih =>
    obtain ⟨j,b,k,e,r,hk⟩ := (openRoute ..).mp h
    cases b with
    | true => simp at hk; omega
    | false =>
      have z : k = 0 := by simpa using hk.symm
      subst k
      exact fun eq => ih r ((dormant _ _).mp (eq ▸ e))

theorem silentShort {w : Word m} {i : Fin 6} (h : route w i 0) :
    m ≤ 2 ∧ (1 ≤ m → i = 1 ∨ i = 2 ∨ i = 3) ∧ (2 ≤ m → i = 1) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    have nz := silentStart h
    obtain ⟨j,b,k,e,r,hk⟩ := (openRoute ..).mp h
    cases b with
    | true => simp at hk; omega
    | false =>
      have z : k = 0 := by simpa using hk.symm
      subst k
      obtain ⟨a,b,c⟩ := ih r
      rcases silentCollapse _ _ _ e with u|u|u|u <;> omega

theorem zeroIff : counts (NormalAt t) 0 ↔ m ≤ 2 := by
  refine ⟨?_,fun h => (shortZero _ (by omega)).1⟩
  rw [routes]
  rintro ⟨i,h⟩
  exact (silentShort h).1

theorem stepLast : ∀ a j q, stepB a j true q = true →
    (∃ r, stepB a j false r = true ∧ r ≠ 0) ∨ (∃ r, stepB a 3 true r = true ∧ r ≠ 0) := by
  decide +kernel

theorem twoGivesOne {t : Fin 2 → ℝ} (h : counts (NormalAt t) 2) :
    counts (NormalAt t) 1 := by
  rw [routes] at h ⊢
  obtain ⟨i,r⟩ := h
  obtain ⟨j,b,k,e,v,hk⟩ := (openRoute ..).mp r
  obtain ⟨q,c,u,f,l,hu⟩ := (openRoute ..).mp v
  have z := ((zeroRoute ..).mp l).2
  have hb : b = true := by cases b <;> cases c <;> simp_all
  have hc : c = true := by cases c <;> simp_all
  subst b c
  rcases stepLast _ _ _ f with ⟨r,g,d⟩|⟨r,g,d⟩
  · exact ⟨i,(openRoute ..).mpr ⟨j,true,0,e,
      (openRoute ..).mpr ⟨r,false,0,g,(zeroRoute ..).mpr ⟨d,rfl⟩,rfl⟩,rfl⟩⟩
  · have a : ∀ d, stepB d 1 false 3 = true := by decide +kernel
    exact ⟨1,(openRoute ..).mpr ⟨3,false,1,a _,
      (openRoute ..).mpr ⟨r,true,0,g,(zeroRoute ..).mpr ⟨d,rfl⟩,rfl⟩,rfl⟩⟩

end
end IntervalCertificates.Pentagons.Projection.Prescribed
