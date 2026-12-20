import IntervalCertificates.ParityGrading

/- Exact middle size in every interval of rank two, and inversion for
additive data aggregated over all containing shortest-path unions. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {A B X F : Finset E} {I : Finset V} {s t v : V}
variable {ℓ : E → ℝ}

theorem splitInterval (L : Finset (Finset E)) (a : A ∈ L) (b : B ∈ L) (lt : A ⊂ B) :
    interval L A B = insert A (insert B (middle L A B)) := by
  ext X
  simp only [interval,middle,mem_insert,mem_filter]
  constructor
  · rintro ⟨m,l,u⟩
    by_cases r : X = A
    · exact .inl r
    by_cases q : X = B
    · exact .inr (.inl q)
    exact .inr (.inr ⟨m,⟨l,fun g => r (Subset.antisymm g l)⟩,
      u,fun g => q (Subset.antisymm u g)⟩)
  rintro (rfl|rfl|⟨m,l,u⟩)
  · exact ⟨a,Subset.rfl,lt.1⟩
  · exact ⟨b,lt.1,Subset.rfl⟩
  exact ⟨m,l.1,u.1⟩

theorem networkDiamond (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t)
    (lt : A ⊂ B) (gap : rank g I B = rank g I A + 2) :
    (middle (closedFamily g ℓ F s t) A B).card = 2 := by
  let M := middle (closedFamily g ℓ F s t) A B
  have ne : A ≠ B := fun z => lt.2 (z ▸ Subset.rfl)
  have u : A ∉ insert B M := by
    intro m
    obtain ⟨_,q,_⟩ := mem_filter.mp ((mem_insert.mp m).resolve_left ne)
    exact q.2 Subset.rfl
  have v : B ∉ M := fun m => (mem_filter.mp m).2.2.2 Subset.rfl
  have c : (∑ X ∈ M, (-1 : ℤ)^(rank g I X - rank g I A)) = - (M.card : ℤ) := by
    calc
      _ = ∑ _X ∈ M, (-1 : ℤ) := by
        refine sum_congr rfl ?_
        intro X m
        obtain ⟨x,l,r⟩ := mem_filter.mp m
        have z := networkRankStrict h a x l
        have w := networkRankStrict h x b r
        rw [show rank g I X - rank g I A = 1 by omega,pow_one]
      _ = _ := by simp
  have d := networkIntervalSum h a b lt
  rw [splitInterval _ a b lt,sum_insert u,sum_insert v,c,Nat.sub_self,
    show rank g I B - rank g I A = 2 by omega] at d
  change M.card = 2
  norm_num at d
  omega

theorem signedEntry (h : Conditions g F I s t ℓ)
    (a : A ∈ closedFamily g ℓ F s t) (b : B ∈ closedFamily g ℓ F s t) :
    (∑ X ∈ interval (closedFamily g ℓ F s t) A B,
      (-1 : ℤ)^(rank g I X - rank g I A)) = if B = A then 1 else 0 := by
  split
  next e =>
    subst B
    have one : interval (closedFamily g ℓ F s t) A A = {A} := by
      ext X
      rw [interval,mem_filter,mem_singleton]
      exact ⟨fun ⟨_,l,u⟩ => Subset.antisymm u l,by rintro rfl; exact ⟨a,Subset.rfl,Subset.rfl⟩⟩
    rw [one,sum_singleton,Nat.sub_self,pow_zero]
  next ne =>
    by_cases sub : A ⊆ B
    · exact networkIntervalSum h a b ⟨sub,fun u => ne (Subset.antisymm u sub)⟩
    apply sum_eq_zero
    intro X m
    obtain ⟨_,l,u⟩ := mem_filter.mp m
    exact (sub (l.trans u)).elim

def above (L : Finset (Finset E)) (X : Finset E) := L.filter fun Y => X ⊆ Y

theorem networkInversion (h : Conditions g F I s t ℓ) (a : A ∈ closedFamily g ℓ F s t)
    (f : Finset E → ℤ) :
    let L := closedFamily g ℓ F s t
    (∑ X ∈ above L A, (-1 : ℤ)^(rank g I X - rank g I A) *
      (∑ Y ∈ above L X, f Y)) = f A := by
  intro L
  let sign (X : Finset E) := (-1 : ℤ)^(rank g I X - rank g I A)
  have u (X : Finset E) :
      sign X * (∑ Y ∈ above L X, f Y) =
        ∑ Y ∈ L, if X ⊆ Y then sign X * f Y else 0 := by
    rw [← sum_filter,mul_sum]
    rfl
  change (∑ X ∈ above L A, sign X * _) = f A
  simp_rw [u]
  rw [sum_comm]
  have eq (Y : Finset E) (m : Y ∈ L) :
      (∑ X ∈ above L A, if X ⊆ Y then sign X * f Y else 0) =
        if Y = A then f Y else 0 := by
    rw [← sum_filter,above,filter_filter,← sum_mul]
    change (∑ X ∈ interval L A Y, (-1 : ℤ)^(rank g I X - rank g I A)) * f Y = _
    rw [signedEntry h a m,ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl eq,sum_ite_eq']
  exact if_pos a

end
end IntervalCertificates.PathParity
