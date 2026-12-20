import IntervalCertificates.GroupCoverClique

/- The union of a graph of all edges meeting C with a clique on
a disjoint vertex set T. Both pieces can have zero vertices. -/
namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
open scoped Classical
noncomputable section

variable {n t k Q e : ℕ} {A U : Finset (Finset ℕ)} {C T : Finset ℕ}

def touches (C B : Finset ℕ) := ∃ x ∈ B, x ∈ C

def block (n : ℕ) (C T : Finset ℕ) :=
  ((range n).powersetCard 2).filter (Allowed C T)

theorem nextPairs (n : ℕ) : pairs (n+1) = pairs n + n := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right]
  change (n+1).choose (1+1) = n.choose 2 + n
  rw [Nat.choose_succ_succ',Nat.choose_one_right,add_comm]

theorem addPairs (a b : ℕ) : pairs (a+b) = a*b + pairs a + pairs b := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    rw [← Nat.add_assoc,nextPairs,ih,nextPairs,Nat.mul_succ]
    omega

theorem noTouch (n : ℕ) (C : Finset ℕ) :
    ((range n).powersetCard 2).filter (fun B => ¬ touches C B) =
      ((range n) \ C).powersetCard 2 := by
  ext B
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨s,b⟩,z⟩
    exact ⟨fun x m => mem_sdiff.mpr ⟨s m,fun v => z ⟨x,m,v⟩⟩,b⟩
  · rintro ⟨s,b⟩
    exact ⟨⟨fun _ m => (mem_sdiff.mp (s m)).1,b⟩,
      fun ⟨_,m,v⟩ => (mem_sdiff.mp (s m)).2 v⟩

theorem touchesCount (sub : C ⊆ range n) :
    (((range n).powersetCard 2).filter (touches C)).card =
    C.card*(n-C.card) + pairs C.card := by
  have b := filter_card_add_filter_neg_card_eq_card (s := (range n).powersetCard 2)
    (touches C)
  rw [noTouch,cliqueCount,cliqueCount,card_sdiff_of_subset sub,card_range] at b
  have h : C.card ≤ n := (card_le_card sub).trans_eq (card_range _)
  have a := addPairs C.card (n-C.card)
  rw [Nat.add_sub_of_le h] at a
  omega

theorem rightBlock (sub : T ⊆ range n) :
    block n C T = ((range n).powersetCard 2).filter (touches C) ∪ T.powersetCard 2 := by
  ext B
  simp only [block,mem_filter,mem_union,mem_powersetCard,Allowed,touches]
  constructor
  · rintro ⟨⟨m,b⟩,v|v⟩
    · exact .inr ⟨v,b⟩
    · exact .inl ⟨⟨m,b⟩,v⟩
  · rintro (⟨h,u⟩|⟨h,u⟩)
    · exact ⟨h,.inr u⟩
    · exact ⟨⟨h.trans sub,u⟩,.inl h⟩

theorem blockCount (a : C ⊆ range n) (b : T ⊆ range n) (d : Disjoint C T) :
    (block n C T).card = C.card*(n-C.card) + pairs C.card + pairs T.card := by
  rw [rightBlock b,card_union_of_disjoint,touchesCount a,cliqueCount]
  rw [disjoint_left]
  intro B l r
  obtain ⟨x,u,v⟩ := (mem_filter.mp l).2
  exact disjoint_left.mp d v ((mem_powersetCard.mp r).1 u)

end
end IntervalCertificates.Acoustic.Capacity.Construction
