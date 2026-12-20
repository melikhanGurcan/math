import IntervalCertificates.GroupCountLift

/- A list of odd blocks may leave arbitrary labels unlisted. Every
   perfect matching would send a distinct separator vertex to each
   listed block, regardless of how the residual labels are covered. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut
noncomputable section

variable {V S A : Finset ℕ} {H T P : Edges}

def Separated (H : Edges) (S A : Finset ℕ) :=
  ∀ e ∈ H, Disjoint e S → e ⊆ A ∨ Disjoint e A

theorem intoSeparator (sim : Simple V H) (perfect : Perfect V H T)
    (sub : A ⊆ V \ S) (odd : A.card % 2 = 1) (sep : Separated H S A) :
    ∃ x ∈ S, ∃ e ∈ T, x ∈ e ∧ ∃ y ∈ e, y ∈ A := by
  obtain ⟨e,h,c⟩ := oddCrossing sim perfect (sub.trans sdiff_subset) odd
  obtain ⟨y,u⟩ := card_pos.mp (show 0 < (e ∩ A).card by omega)
  obtain ⟨p,q⟩ := mem_inter.mp u
  have hit : ¬ Disjoint e S := by
    intro dis
    rcases sep e (perfect.sub h) dis with a | b
    · rw [inter_eq_left.mpr a,(sim _ (perfect.sub h)).2] at c
      omega
    exact disjoint_left.mp b p q
  obtain ⟨x,m,n⟩ := not_disjoint_iff.mp hit
  exact ⟨x,n,e,h,m,y,p,q⟩

theorem partialOddDeficit (sim : Simple V H)
    (blocks : ∀ A ∈ P, A ⊆ V \ S ∧ A.card % 2 = 1 ∧ Separated H S A)
    (unique : ∀ A ∈ P, ∀ B ∈ P, ∀ y ∈ A, y ∈ B → A = B)
    (deficit : S.card < P.card) : ¬ ∃ T, Perfect V H T := by
  rintro ⟨T,perfect⟩
  have send (A : Finset ℕ) : ∃ x, A ∈ P → x ∈ S ∧ ∃ e ∈ T, x ∈ e ∧ ∃ y ∈ e, y ∈ A := by
    by_cases a : A ∈ P
    · obtain ⟨sub,odd,sep⟩ := blocks A a
      obtain ⟨x,h⟩ := intoSeparator sim perfect sub odd sep
      exact ⟨x,fun _ => h⟩
    exact ⟨0,fun h => (a h).elim⟩
  let f := fun A => (send A).choose
  have spec (A : Finset ℕ) (a : A ∈ P) :
      f A ∈ S ∧ ∃ e ∈ T, f A ∈ e ∧ ∃ y ∈ e, y ∈ A := (send A).choose_spec a
  have sub : P.image f ⊆ S := by
    intro x m
    obtain ⟨A,h,rfl⟩ := mem_image.mp m
    exact (spec A h).1
  have inj : Set.InjOn f ↑P := by
    intro A a B b eq
    obtain ⟨s,e,h,i,y,k,l⟩ := spec A a
    obtain ⟨_,u,p,j,z,r,g⟩ := spec B b
    rw [← eq] at j
    have same := sameEdge sim perfect h p i j
    subst u
    have one : (e.erase (f A)).card = 1 := by
      rw [card_erase_of_mem i,(sim _ (perfect.sub h)).2]
    have yi : y ≠ f A := fun o => (mem_sdiff.mp ((blocks _ a).1 l)).2 (o.symm ▸ s)
    have zi : z ≠ f A := fun o => (mem_sdiff.mp ((blocks _ b).1 g)).2 (o.symm ▸ s)
    have yn := mem_erase.mpr ⟨yi,k⟩
    have zn := mem_erase.mpr ⟨zi,r⟩
    obtain ⟨x,c⟩ := card_eq_one.mp one
    rw [c,mem_singleton] at yn zn
    exact unique A a B b y l ((yn.trans zn.symm).symm ▸ g)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  exact (not_le_of_gt deficit) bound

end
end IntervalCertificates.Acoustic.Capacity.Berge
