import IntervalCertificates.GroupCountSwap

/- In the minimum defining the lower endpoint one may first maximize
   compulsory overlap, then the number of incident labels at equal
   overlap. Extra labels beyond the quota are allowed in this tie break. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V : Finset ℕ} {E H T M : Edges} {N D F : ℕ}

def Preferred (N F : ℕ) (E H T : Edges) :=
  T ∈ seeds N F H ∧ ∀ M ∈ seeds N F H,
    (M ∩ E).card ≤ (T ∩ E).card ∧
    ((M ∩ E).card = (T ∩ E).card → (verts (E ∪ M)).card ≤ (verts (E ∪ T)).card)

theorem stepCost (same : T.card = M.card) (better : (T ∩ E).card < (M ∩ E).card)
    (loss : (verts (E ∪ T)).card ≤ (verts (E ∪ M)).card + 1) (t : ℕ) :
    quotaCost t (E ∪ M) ≤ quotaCost t (E ∪ T) := by
  have a := card_union_add_card_inter E T
  have b := card_union_add_card_inter E M
  rw [inter_comm] at a b
  unfold quotaCost
  omega

/-- An improvement of overlap need only be local for a maximum matching.
    In the other case, the label deficit is already at most one. -/
theorem improveSeed (sim : Simple V H) (a : T ∈ seeds N F H) (b : M ∈ seeds N F H)
    (better : (T ∩ E).card < (M ∩ E).card) (D : ℕ) :
    ∃ Q ∈ seeds N F H, (T ∩ E).card < (Q ∩ E).card ∧
      quotaCost (N-F-D) (E ∪ Q) ≤ quotaCost (N-F-D) (E ∪ T) := by
  obtain ⟨t,p,sz⟩ := seedIff.mp a
  obtain ⟨m,q,ms⟩ := seedIff.mp b
  change (verts T).card = 2 * T.card at p
  change (verts M).card = 2 * M.card at q
  by_cases full : required N F H = rank H
  · have topT : Top H T := ⟨t,sz.trans full,by rw [p,sz,full]⟩
    have topM : Top H M := ⟨m,ms.trans full,by rw [q,ms,full]⟩
    obtain ⟨Q,w,g,l⟩ := improveTop sim topT topM better
    have eq := w.size.trans full.symm
    exact ⟨Q,seedIff.mpr ⟨w.sub,packed w,eq⟩,g,stepCost (sz.trans eq.symm) g l _⟩
  · refine ⟨M,b,better,?_⟩
    have labels := card_le_card (labelsMono (show M ⊆ E ∪ M from subset_union_right))
    have eq := requiredMin N F H
    have one : N-F-D - (verts (E ∪ M)).card ≤ 1 := by omega
    have u := card_union_add_card_inter E T
    have v := card_union_add_card_inter E M
    rw [inter_comm] at u v
    unfold quotaCost
    omega

theorem bestOverlap (sim : Simple V H) (E : Edges) (N D F : ℕ) :
    ∃ T ∈ seeds N F H, seedCost N D F E H = quotaCost (N-F-D) (E ∪ T) ∧
      ∀ M ∈ seeds N F H, (M ∩ E).card ≤ (T ∩ E).card := by
  let family := (seeds N F H).filter fun S =>
    seedCost N D F E H = quotaCost (N-F-D) (E ∪ S)
  obtain ⟨A,h,z⟩ := seedOptimal sim N D F E
  obtain ⟨T,t,best⟩ := exists_max_image family (fun S => (S ∩ E).card)
    ⟨A,mem_filter.mpr ⟨h,z⟩⟩
  obtain ⟨a,eq⟩ := mem_filter.mp t
  refine ⟨T,a,eq,?_⟩
  intro M b
  by_contra! better
  obtain ⟨Q,w,g,u⟩ := improveSeed sim a b better D
  have min : Q ∈ family :=
    mem_filter.mpr ⟨w,le_antisymm (seedBound w D E) (u.trans eq.ge)⟩
  exact (not_le_of_gt g) (best Q min)

/-- Every lexicographic optimizer simultaneously minimizes the completion
    cost for each D with the same N, F, E and H. -/
theorem preferredOptimal (sim : Simple V H) (opt : Preferred N F E H T) (D : ℕ) :
    seedCost N D F E H = quotaCost (N-F-D) (E ∪ T) := by
  obtain ⟨M,m,eq,best⟩ := bestOverlap sim E N D F
  obtain ⟨le,tie⟩ := opt.2 M m
  have labels := tie (le_antisymm le (best T opt.1))
  have same := (seedIff.mp opt.1).2.2.trans (seedIff.mp m).2.2.symm
  have u := card_union_add_card_inter E T
  have v := card_union_add_card_inter E M
  rw [inter_comm] at u v
  refine le_antisymm (seedBound opt.1 D E) ?_
  rw [eq]
  unfold quotaCost
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
