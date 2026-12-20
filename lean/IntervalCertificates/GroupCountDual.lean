import IntervalCertificates.GroupCountPrice

/- Mathematical soundness of two certificate forms for perfect matchings.
   Vertex potentials may be negative. Odd-set prices must be nonnegative.
   Doubled edge costs and dual values are exact integers. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V R A : Finset ℕ} {H T P : Edges} {w : Finset ℕ → ℤ}

structure Perfect (V : Finset ℕ) (H T : Edges) : Prop where
  sub : T ⊆ H
  pack : Packed id T
  cover : verts T = V

theorem packedSubfamily (sim : Simple V T) (p : Packed id T) {M : Edges}
    (inc : M ⊆ T) : Packed id M :=
  le_antisymm (twoSlots id M fun e h => (sim e (inc h)).2.le) (packedLower sim p inc)

theorem oddCrossing (sim : Simple V H) (perfect : Perfect V H T)
    (sub : A ⊆ V) (odd : A.card % 2 = 1) :
    ∃ e ∈ T, (e ∩ A).card = 1 := by
  by_contra none
  have simple : Simple V T := fun e h => sim e (perfect.sub h)
  have insideAll : A ⊆ verts (inside T A) := by
    intro x hx
    have m := sub hx
    rw [← perfect.cover] at m
    obtain ⟨e,he,u⟩ := mem_biUnion.mp m
    have inc : e ⊆ A := by
      by_contra outside
      have strict : e ∩ A ⊂ e :=
        ⟨inter_subset_left,fun all => outside (all.trans inter_subset_right)⟩
      have upper := card_lt_card strict
      have lower : 0 < (e ∩ A).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨u,hx⟩⟩
      have two := (simple e he).2
      exact none ⟨e,he,by omega⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,inc⟩,u⟩
  have eq := Subset.antisymm insideAll (inPart T A)
  have p : (verts (inside T A)).card = 2 * (inside T A).card :=
    packedSubfamily simple perfect.pack (filter_subset _ _)
  rw [← eq] at p
  omega

def cutFee (z : Finset ℕ → ℤ) (e A : Finset ℕ) : ℤ :=
  if (e ∩ A).card = 1 then z A else 0

structure Prices (V : Finset ℕ) (H : Edges) (w : Finset ℕ → ℤ)
    (y : ℕ → ℤ) (P : Edges) (z : Finset ℕ → ℤ) : Prop where
  sets : ∀ A ∈ P, A ⊆ V ∧ A.card % 2 = 1 ∧ 0 ≤ z A
  inequalities : ∀ e ∈ H, (∑ i ∈ e, y i) + (∑ A ∈ P, cutFee z e A) ≤ 2 * w e

variable {y : ℕ → ℤ} {z : Finset ℕ → ℤ}

theorem doubledBound (sim : Simple V H) (prices : Prices V H w y P z)
    (perfect : Perfect V H T) :
    (∑ i ∈ V, y i) + (∑ A ∈ P, z A) ≤ 2 * (∑ e ∈ T, w e) := by
  have simple : Simple V T := fun e h => sim e (perfect.sub h)
  have exactly : (∑ e ∈ T, ∑ i ∈ e, y i) = ∑ i ∈ V, y i := by
    rw [← perfect.cover,verts,sum_biUnion (packedDistinct simple perfect.pack)]
    rfl
  have atLeast (A : Finset ℕ) (a : A ∈ P) : z A ≤ ∑ e ∈ T, cutFee z e A := by
    obtain ⟨sub,odd,pos⟩ := prices.sets A a
    obtain ⟨e,he,c⟩ := oddCrossing sim perfect sub odd
    have nonneg (b : Finset ℕ) (_ : b ∈ T) : 0 ≤ cutFee z b A := by
      unfold cutFee
      split
      · exact pos
      · exact le_rfl
    have one := single_le_sum nonneg he
    rwa [show cutFee z e A = z A by rw [cutFee,if_pos c]] at one
  have dual := sum_le_sum (s:=T) fun e h => prices.inequalities e (perfect.sub h)
  rw [sum_add_distrib,exactly,← mul_sum] at dual
  have contributions := sum_le_sum atLeast
  rw [sum_comm] at contributions
  exact (add_le_add le_rfl contributions).trans dual

theorem doubledOptimal (sim : Simple V H) (prices : Prices V H w y P z)
    (perfect : Perfect V H T)
    (tight : (∑ i ∈ V, y i) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ T, w e)) :
    Perfect V H T ∧ ∀ M, Perfect V H M → (∑ e ∈ T, w e) ≤ ∑ e ∈ M, w e := by
  refine ⟨perfect,?_⟩
  intro M m
  have bound := doubledBound sim prices m
  omega

theorem oddCharge (proper : Proper H) (v : Valid H R P) (odd : ∀ A ∈ P, A.card % 2 = 1) :
    2 * cost P + P.card = R.card := by
  induction P using Finset.induction_on generalizing R with
  | empty =>
    have no : R = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => by
      obtain ⟨A,a,_⟩ := v.covers x h
      exact notMem_empty _ a
    simp [cost,no]
  | @insert A P fresh ih =>
    have a := mem_insert_self A P
    obtain ⟨x,hx⟩ := (v.blocks A a).1
    obtain ⟨s,t⟩ := peelBlock proper v a hx
    rw [erase_insert fresh] at t
    have k := ih t fun B h => odd B (mem_insert_of_mem h)
    rw [card_sdiff_of_subset s.sub] at k
    have size := card_le_card s.sub
    have parity := odd A a
    rw [cost,sum_insert fresh,card_insert_of_notMem fresh]
    unfold cost at k
    omega

theorem oddDeficit (sim : Simple V H) (sub : R ⊆ V) (v : Valid H R P)
    (odd : ∀ A ∈ P, A.card % 2 = 1) (deficit : (V \ R).card < P.card) :
    ¬ ∃ M, Perfect V H M := by
  rintro ⟨M,m⟩
  have upperBound := (upper (m.sub.trans (saturation (Subset.refl H) v).1) m.pack).trans
    (matchingCap sim (Subset.refl H) v)
  have size : (verts M).card = 2 * M.card := m.pack
  rw [m.cover] at size
  have bound := oddCharge (nonemptyEdges sim) v odd
  have parts := card_sdiff_add_card_eq_card sub
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
