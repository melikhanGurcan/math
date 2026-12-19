import IntervalCertificates.ParityLive

/- A signed cancellation over all locally balanced edge selections.
The orientation test counts internal vertices touched by the selection. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

def degree (g : Network V E) (I : Finset V) (X : Finset E) : ℕ :=
  X.card + (I.filter (Incident g.dst X)).card

def weight (g : Network V E) (I : Finset V) (X : Finset E) : ℤ :=
  if Balanced g I X then (-1)^degree g I X else 0

def selections (g : Network V E) (F : Finset E) (I : Finset V) :=
  F.powerset.filter (Balanced g I)

theorem stepWeight (g : Network V E) (X : Finset E) (hv : v ∉ I) :
    weight g (insert v I) X =
    (if ¬ Incident g.dst X v then weight g I X else 0) +
    (if ¬ Incident g.src X v then weight g I X else 0) - weight g I X := by
  have e : Balanced g (insert v I) X ↔
      (Incident g.dst X v ↔ Incident g.src X v) ∧ Balanced g I X := by
    simp only [Balanced,forall_mem_insert]
  have fresh : v ∉ I.filter (Incident g.dst X) := fun m => hv (mem_filter.mp m).1
  unfold weight degree
  rw [filter_insert]
  by_cases a : Incident g.dst X v <;> by_cases b : Incident g.src X v <;>
    by_cases c : Balanced g I X <;>
    simp [e,a,b,c,card_insert_of_notMem fresh,pow_add]

theorem signedZero (h : Live g F I) :
    (∑ X ∈ F.powerset, weight g I X) = 0 := by
  induction I using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨e,he,_⟩ := h fun _ => False
    simp only [weight,Balanced,notMem_empty,false_implies,implies_true,if_true,
      degree,filter_empty,card_empty,add_zero]
    exact sum_powerset_neg_one_pow_card_of_nonempty ⟨e,he⟩
  | @insert v I hv ih =>
    simp_rw [stepWeight g _ hv]
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,
      excludeAtSubsets,excludeAtSubsets,ih (liveDst hv h),ih (liveSrc hv h),ih (liveDrop h)]
    rfl

theorem signedSelections (h : Live g F I) :
    (∑ X ∈ selections g F I, (-1 : ℤ)^degree g I X) = 0 := by
  rw [selections,sum_filter]
  exact signedZero h

theorem signedRoute (hs : s ∉ I) (ht : t ∉ I) (ne : s ≠ t) (h : Reach g F s t) :
    (∑ X ∈ selections g F I, (-1 : ℤ)^degree g I X) = 0 :=
  signedSelections (routeLive hs ht ne h)

end
end IntervalCertificates.PathParity
