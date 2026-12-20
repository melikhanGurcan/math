import IntervalCertificates.HiddenBalance
import IntervalCertificates.HiddenPrice

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type}

def Capacity (t : I → ℝ) (ε : ℝ) (p : Finset I) (k : ℕ) :=
  ∀ x : ℝ, (stripe t p x ε).card ≤ k

def tailSet (t : I → ℝ) (p : Finset I) (x : ℝ) := p.filter fun i => x < t i

variable {t : I → ℝ} {ε : ℝ} {i : I} {s p : Finset I} {k : ℕ}

theorem tailFull (x : ℝ) (all : ∀ j ∈ p, x < t j) : tailSet t p x = p := by
  ext j
  exact mem_filter.trans ⟨fun e => e.1,fun a => ⟨a,all j a⟩⟩

variable [DecidableEq I]

theorem countTail (pos : 0 ≤ ε) (s : Finset I) (i : I) :
    tailSet t (s.erase i) (t i + 2*ε) = beyond t ε s i := by
  ext j
  simp only [tailSet,beyond,mem_filter,mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  rintro ⟨h,g⟩
  exact ⟨⟨by rintro rfl; linarith,h⟩,g⟩

/-- A new marked index can be charged to the first window.
    All indices beyond that window have already been accounted for. -/
theorem addMark (cap : Capacity t ε p k)
    (space : (insert i p).card ≤ (beyond t ε p i).card + k) :
    Capacity t ε (insert i p) k := by
  intro x
  by_cases inside : |x - t i| ≤ ε
  · have dis : Disjoint (stripe t (insert i p) x ε) (beyond t ε p i) := by
      apply disjoint_left.mpr
      intro j hj h
      have u := abs_le.mp (mem_filter.mp hj).2
      have v := (mem_filter.mp h).2
      linarith [(abs_le.mp inside).2]
    have inc : stripe t (insert i p) x ε ∪ beyond t ε p i ⊆ insert i p :=
      union_subset (filter_subset ..) ((filter_subset ..).trans (subset_insert ..))
    have sum := card_le_card inc
    rw [card_union_of_disjoint dis] at sum
    omega
  unfold stripe
  rw [filter_insert,if_neg inside]
  exact cap x

/-- For a fixed price, mark an entry when its addition increases
    the optimum. The invariant keeps the exact price of every strict
    time suffix, even with coincident arrivals and zero window width. -/
theorem increments (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (k : ℕ) :
    ∃ p ⊆ s, Capacity t ε p k ∧ p.card = priced t ε s k ∧
      ∀ x, (tailSet t p x).card = priced t ε (tailSet t s x) k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s = ∅
    · have z := pricedLe t ε ∅ k 0
      have y := bound (t := t) (ε := ε) (allDrops t ε ∅ 0)
      have c : priced t ε ∅ k = 0 := by simp only [card_empty,zero_mul] at *; omega
      subst s
      exact ⟨∅,Subset.rfl,by simp [Capacity,stripe],by simp [c],by simp [tailSet,c]⟩
    obtain ⟨i,hi,left⟩ := exists_min_image s t (nonempty_iff_ne_empty.mpr e)
    obtain ⟨p,sub,cap,num,tail⟩ := ih _ (erase_ssubset hi)
    have prev : p ⊆ s := sub.trans (erase_subset ..)
    have absent : i ∉ p := fun h => notMem_erase _ _ (sub h)
    have lift (q : Finset I) (qs : q ⊆ s) (restrict : q.erase i = p)
        (size : q.card = priced t ε s k) :
        ∀ x, (tailSet t q x).card = priced t ε (tailSet t s x) k := by
      intro x
      by_cases e : x < t i
      · have all : ∀ j ∈ s, x < t j := fun j hj => lt_of_lt_of_le e (left j hj)
        rw [tailFull x (fun j hj => all j (qs hj)),tailFull x all]
        exact size
      have eq (u : Finset I) : tailSet t (u.erase i) x = tailSet t u x := by
        ext j
        simp only [tailSet,mem_filter,mem_erase]
        constructor
        · exact fun h => ⟨h.1.2,h.2⟩
        exact fun h => ⟨⟨by rintro rfl; exact e h.2,h.1⟩,h.2⟩
      rw [← eq q,restrict,tail,eq]
    by_cases paid : p.card = priced t ε s k
    · exact ⟨p,prev,cap,paid,lift p prev (erase_eq_of_notMem absent) paid⟩
    have qs := insert_subset hi prev
    have size : (insert i p).card = priced t ε s k := by
      have a := pricedMono (t := t) (ε := ε) (k := k) (erase_subset i s)
      have b := priceDrop (ε := ε) (k := k) hi left
      rw [card_insert_of_notMem absent]
      omega
    refine ⟨_,qs,addMark cap ?_,size,lift _ qs (erase_insert absent) size⟩
    have endEq := tail (t i + 2*ε)
    rw [countTail pos] at endEq
    change (beyond t ε p i).card = _ at endEq
    rw [size,endEq]
    exact priceWindow hi left

end
end IntervalCertificates.Acoustic.Hidden.Residual
