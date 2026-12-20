import IntervalCertificates.GroupJoin
import IntervalCertificates.GroupExtension

/- A single cover-plus-clique construction gives all three capacities.
Use the last centre as the hub in the first graph. -/
namespace IntervalCertificates.Acoustic.Capacity.Construction
open Finset Isolated Budget
open scoped Classical
noncomputable section

variable {n t k Q e : ℕ} {A U : Finset (Finset ℕ)} {C T : Finset ℕ}

theorem seedMember (kp : 0 < k) (hn : t ≤ n) {i : ℕ} (m : i < t-k) :
    Isolated.edge k i ∈ (range n).powersetCard 2 := by
  rw [mem_powersetCard]
  constructor
  · intro x z
    simp only [Isolated.edge,mem_insert,mem_singleton] at z
    exact mem_range.mpr (by omega)
  exact card_pair (by omega)

theorem makeBlock (kp : 0 < k) (hn : t ≤ n)
    (a : C ⊆ range n) (b : T ⊆ range n) (d : Disjoint C T)
    (cap : C.card + T.card/2 ≤ k)
    (keep : ∀ i < t-k, Allowed C T (Isolated.edge k i)) :
    Reservoir n t k (C.card*(n-C.card) + pairs C.card + pairs T.card) (block n C T) := by
  refine ⟨filter_subset _ _,blockCount a b d,?_,?_⟩
  · intro B h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨seedMember kp hn (mem_range.mp m),keep i (mem_range.mp m)⟩
  intro W sub p
  exact (matchingBound (U:=W) (C:=C) (T:=T)
    (fun _ m => (mem_powersetCard.mp (mem_filter.mp (sub m)).1).2)
    (fun _ m => (mem_filter.mp (sub m)).2) p).trans cap

theorem universal (kp : 0 < k) (hn : t ≤ n) (hk : 2*k ≤ t) :
    ∃ A, Reservoir n t k (n-1 + pairs (2*k-1)) A := by
  let C : Finset ℕ := {k-1}
  let T := (range (2*k)).erase (k-1)
  have a : C ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have b : T ⊆ range n := (erase_subset _ _).trans (range_mono (by omega))
  have d : Disjoint C T := by simp [C,T]
  have c : C.card = 1 := card_singleton _
  have z : T.card = 2*k-1 := by
    unfold T
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
  have h := makeBlock (t:=t) kp hn a b d (by omega) (by
    intro i m
    by_cases e : i < k-1
    · left
      intro x u
      simp only [Isolated.edge,mem_insert,mem_singleton] at u
      exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    · right
      refine ⟨k-1,?_,mem_singleton_self _⟩
      simp only [Isolated.edge,mem_insert,mem_singleton]
      omega)
  rw [c,z,one_mul,show pairs 1 = 0 by rfl,add_zero] at h
  exact ⟨_,h⟩

theorem centres (kp : 0 < k) (hn : t ≤ n) (hk : 2*k ≤ t) :
    ∃ A, Reservoir n t k (k*(n-k) + pairs k) A := by
  have h := makeBlock (t:=t) kp hn (C:=range k) (T:=∅)
    (range_mono (by omega)) (empty_subset _) (by simp) (by simp) (by
      intro i _
      right
      exact ⟨min i (k-1),mem_insert_self ..,mem_range.mpr (by omega)⟩)
  rw [card_range,card_empty,show pairs 0 = 0 by rfl,add_zero] at h
  exact ⟨_,h⟩

theorem dense (kp : 0 < k) (hn : t ≤ n) (ht : t ≤ 2*k+1) :
    ∃ A, Reservoir n t k (pairs (min n (2*k+1))) A := by
  let z := min n (2*k+1)
  have a : t ≤ z := le_min hn ht
  have h := makeBlock (t:=t) kp hn (C:=∅) (T:=range z)
    (empty_subset _) (range_mono (min_le_left ..)) (by simp)
    (by rw [card_empty,card_range];unfold z;omega) (by
      intro i m
      left
      exact (mem_powersetCard.mp (seedMember kp a m)).1)
  rw [card_empty,card_range,zero_mul,show pairs 0 = 0 by rfl,zero_add,zero_add] at h
  exact ⟨_,h⟩

end
end IntervalCertificates.Acoustic.Capacity.Construction
