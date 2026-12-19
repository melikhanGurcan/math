import IntervalCertificates.AcousticCounts

namespace IntervalCertificates.Acoustic
open Finset
variable {I B : Type} [DecidableEq I] [DecidableEq B]
variable (f : I → Finset B)

/-- For masks of size at most two, equality means a family of
    disjoint pairs. Singletons can never be in the packing. -/
def Packed (T : Finset I) : Prop := (T.biUnion f).card = 2 * T.card

omit [DecidableEq I] in
theorem twoSlots (S : Finset I) (small : ∀ i ∈ S, (f i).card ≤ 2) :
    (S.biUnion f).card ≤ 2 * S.card := by
  calc
    _ ≤ ∑ i ∈ S, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, 2 := sum_le_sum small
    _ = _ := by simp [mul_comm]

/-- Greedily keep exactly the steps which gain two new labels.
    The retained pairs witness every unit of coverage above |S|. -/
theorem extractPacking (S : Finset I) (small : ∀ i ∈ S, (f i).card ≤ 2) :
    ∃ T ⊆ S, Packed f T ∧ (S.biUnion f).card ≤ S.card + T.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp [Packed],by simp⟩
  | @insert a s ha ih =>
    have sub := subset_insert a s
    obtain ⟨t,ht,hp,hb⟩ := ih (fun i hi => small i (sub hi))
    have hs := small a (mem_insert_self ..)
    rw [card_insert_of_notMem ha,biUnion_insert]
    by_cases e : (f a ∪ s.biUnion f).card ≤ (s.biUnion f).card + 1
    · exact ⟨t,ht.trans sub,hp,by omega⟩
    have u := card_union_add_card_inter (f a) (s.biUnion f)
    have z : (f a ∩ s.biUnion f).card = 0 := by omega
    have w : f a ∩ t.biUnion f ⊆ f a ∩ s.biUnion f := by
      intro b h
      obtain ⟨fa,m⟩ := mem_inter.mp h
      obtain ⟨j,hj,hb⟩ := mem_biUnion.mp m
      exact mem_inter.mpr ⟨fa,mem_biUnion.mpr ⟨j,ht hj,hb⟩⟩
    have v := card_le_card w
    have p := card_union_add_card_inter (f a) (t.biUnion f)
    have at' : a ∉ t := fun h => ha (ht h)
    refine ⟨insert a t,insert_subset_insert a ht,?_,?_⟩
    · unfold Packed at hp ⊢
      rw [card_insert_of_notMem at',biUnion_insert]
      omega
    · rw [card_insert_of_notMem at']
      omega

/-- Add an unused site hitting an uncovered label at each step, or
    any unused site once all labels have been covered. -/
theorem growCoverage (A T : Finset I) (ht : T ⊆ A) (k : ℕ)
    (lo : T.card ≤ k) (hi : k ≤ A.card) :
    ∃ S ⊆ A, S.card = k ∧
      min (A.biUnion f).card ((T.biUnion f).card + (k - T.card)) ≤ (S.biUnion f).card := by
  induction k,lo using Nat.le_induction with
  | base => exact ⟨T,ht,rfl,by simp⟩
  | succ k lk ih =>
    obtain ⟨s,hs,hc,hb⟩ := ih (by omega)
    have step : ∃ a ∈ A, a ∉ s ∧
        min (A.biUnion f).card ((s.biUnion f).card + 1) ≤ (f a ∪ s.biUnion f).card := by
      by_cases e : A.biUnion f ⊆ s.biUnion f
      · obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card (show s.card < A.card by omega)
        exact ⟨a,ha,h,(min_le_left ..).trans (card_le_card (e.trans (subset_union_right ..)))⟩
      obtain ⟨b,hb,h⟩ := not_subset.mp e
      obtain ⟨a,ha,ba⟩ := mem_biUnion.mp hb
      refine ⟨a,ha,fun as' => h (mem_biUnion.mpr ⟨a,as',ba⟩), (min_le_right ..).trans ?_⟩
      rw [← card_insert_of_notMem h]
      exact card_le_card (insert_subset (mem_union_left _ ba) (subset_union_right ..))
    obtain ⟨a,ha,h,e⟩ := step
    refine ⟨insert a s,insert_subset ha hs,by rw [card_insert_of_notMem h,hc],?_⟩
    rw [biUnion_insert]
    omega

/-- Partial coverage with a fixed mask per available site. Both the
    two-slot bound and the packing bound are attained simultaneously. -/
theorem exactPartial (A T : Finset I) (ht : T ⊆ A) (hp : Packed f T)
    (large : ∀ U ⊆ A, Packed f U → U.card ≤ T.card)
    (small : ∀ i ∈ A, (f i).card ≤ 2) (b k : ℕ) :
    (∃ S ⊆ A, S.card = k ∧ b ≤ (S.biUnion f).card) ↔
    k ≤ A.card ∧ b ≤ (A.biUnion f).card ∧ b ≤ 2*k ∧ b ≤ k + T.card := by
  constructor
  · rintro ⟨s,hs,rfl,h⟩
    have a := fun i (hi : i ∈ s) => small i (hs hi)
    obtain ⟨u,hu,p,v⟩ := extractPacking f s a
    refine ⟨card_le_card hs,h.trans (card_le_card ?_),h.trans (twoSlots f s a),
      h.trans (v.trans (Nat.add_le_add_left (large _ (hu.trans hs) p) _))⟩
    intro y hy
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,hs hi,hb⟩
  · rintro ⟨hi,hb,h2,h⟩
    unfold Packed at hp
    by_cases lo : T.card ≤ k
    · obtain ⟨s,hs,e,v⟩ := growCoverage f A T ht k lo hi
      exact ⟨s,hs,e,by omega⟩
    obtain ⟨s,_,hs,e⟩ := exists_subsuperset_card_eq (empty_subset T) (show (∅ : Finset I).card ≤ k by simp) (show k ≤ T.card by omega)
    have w : T.biUnion f ⊆ s.biUnion f ∪ (T \ s).biUnion f := by
      intro b h
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
      by_cases t : i ∈ s
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,t,hb⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,t⟩,hb⟩)
    have c := (card_le_card w).trans (card_union_le ..)
    have x := twoSlots f (T \ s) fun i h => small i (ht (mem_sdiff.mp h).1)
    rw [card_sdiff_of_subset hs] at x
    exact ⟨s,hs.trans ht,e,by omega⟩

end IntervalCertificates.Acoustic
