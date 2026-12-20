import IntervalCertificates.SharedCenter

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared
open Finset
noncomputable section

variable {Y J : Type} (a : Finset Y) (b : Finset J) (w : Y × J → ℕ)

def total (b : Finset J) (w : Y × J → ℕ) (y : Y) :=
  ∑ j ∈ b, w (y,j)

/-- Row excess above a common integer threshold. -/
def excess (a : Finset Y) (b : Finset J) (w : Y × J → ℕ) (k : ℕ) :=
  ∑ y ∈ a, (total b w y - b.card*k)

theorem perRow (k : ℕ) (y : Y) :
    total b w y - b.card*k ≤ ∑ j ∈ b, (w (y,j) - k) := by
  have h : total b w y ≤ ∑ j ∈ b, (k + (w (y,j) - k)) :=
    sum_le_sum (fun j _ => by omega)
  rw [sum_add_distrib, sum_const_nat (m := k) (fun _ _ => rfl)] at h
  omega

/-- Cluster selection for any finite number of receivers. Each row is an
    independent assignment of its covered indices to the same number of
    slots. The selected slots retain at least the stated total weight. -/
theorem selectRows {p : Y} (hp : p ∈ a) (k : ℕ)
    (big : b.card*k ≤ total b w p) :
    ∃ t ⊆ a ×ˢ b, t.card = b.card ∧
    b.card*k + min b.card (excess a b w k) ≤ ∑ z ∈ t, w z := by
  classical
  let row : Finset (Y × J) := {p} ×ˢ b
  let other := (a.erase p) ×ˢ b
  let low := row.filter fun z => w z ≤ k
  let high := other.filter fun z => k < w z
  have count : row.card = b.card := by simp [row]
  have fixed : (∑ z ∈ row, w z) = total b w p := by simp [row,total]
  have choose (r v : Finset (Y × J)) (hr : r ⊆ low) (hv : v ⊆ high)
      (same : r.card = v.card) :
      (row \ r) ∪ v ⊆ a ×ˢ b ∧ ((row \ r) ∪ v).card = b.card ∧
      (∑ z ∈ (row \ r) ∪ v, w z) = (∑ z ∈ row \ r, w z) + ∑ z ∈ v, w z := by
    have dis : Disjoint (row \ r) v := by
      apply disjoint_left.mpr
      intro z hz vz
      have e : z.1 = p := mem_singleton.mp (mem_product.mp (mem_sdiff.mp hz).1).1
      exact (mem_erase.mp (mem_product.mp (mem_filter.mp (hv vz)).1).1).1 e
    refine ⟨?_,?_,sum_union dis⟩
    · intro z hz
      rcases mem_union.mp hz with x|x
      · obtain ⟨u,v⟩ := mem_product.mp (mem_sdiff.mp x).1
        exact mem_product.mpr ⟨(singleton_subset_iff.mpr hp) u,v⟩
      obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp (hv x)).1
      exact mem_product.mpr ⟨(mem_erase.mp u).2,v⟩
    rw [card_union_of_disjoint dis,← same,
      card_sdiff_add_card_eq_card (hr.trans (filter_subset ..)),count]
  by_cases many : low.card ≤ high.card
  · obtain ⟨v,hv,n⟩ := exists_subset_card_eq many
    obtain ⟨s,u,e⟩ := choose low v (Subset.rfl) hv n.symm
    refine ⟨_,s,u,?_⟩
    have all : ∀ z ∈ (row \ low) ∪ v, k+1 ≤ w z := by
      intro z hz
      rcases mem_union.mp hz with x|x
      · obtain ⟨m,r⟩ := mem_sdiff.mp x
        exact Nat.lt_of_not_ge (fun le => r (mem_filter.mpr ⟨m,le⟩))
      exact (mem_filter.mp (hv x)).2
    have g := sum_le_sum (f := fun _ => k+1) (g := w) all
    rw [sum_const_nat (m := k+1) (fun _ _ => rfl),u,Nat.mul_succ] at g
    omega
  obtain ⟨r,hr,n⟩ := exists_subset_card_eq (le_of_not_ge many)
  obtain ⟨s,u,e⟩ := choose r high hr (Subset.rfl) n
  refine ⟨_,s,u,?_⟩
  rw [e]
  have small := sum_le_sum (s := r) (f := w) (g := fun _ => k)
    (fun _ h => (mem_filter.mp (hr h)).2)
  rw [sum_const_nat (m := k) (fun _ _ => rfl),n] at small
  have rest := sum_sdiff (f := w) (show r ⊆ row from hr.trans (filter_subset ..))
  have plus : (∑ z ∈ high, w z) = high.card*k + ∑ z ∈ other, (w z - k) := by
    have inc : (∑ z ∈ high, (w z - k)) = ∑ z ∈ other, (w z - k) := by
      apply sum_subset (filter_subset ..)
      intro z hz hn
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    rw [← inc,← sum_const_nat (s := high) (f := fun _ => k) (fun _ _ => rfl),
      ← sum_add_distrib]
    exact sum_congr rfl fun z hz => (Nat.add_sub_of_le (mem_filter.mp hz).2.le).symm
  have lo : excess (a.erase p) b w k ≤ ∑ z ∈ other, (w z - k) := by
    unfold other
    rw [sum_product]
    exact sum_le_sum (fun y _ => perRow b w k y)
  have pos : excess a b w k = total b w p - b.card*k + excess (a.erase p) b w k :=
    (add_sum_erase a (fun y => total b w y - b.card*k) hp).symm
  omega


/-- A balanced row either stays below the threshold or consists of
    threshold and threshold-plus-one entries. -/
def Balanced (a : Finset Y) (b : Finset J) (w : Y × J → ℕ) (k : ℕ) :=
  ∀ y ∈ a, (∀ j ∈ b, w (y,j) ≤ k) ∨ (∀ j ∈ b, k ≤ w (y,j) ∧ w (y,j) ≤ k+1)

theorem balancedExcess {k : ℕ} (bal : Balanced a b w k) :
    (∑ z ∈ a ×ˢ b, (w z - k)) = excess a b w k := by
  rw [sum_product]
  apply sum_congr rfl
  intro y hy
  rcases bal y hy with le|ge
  · apply le_antisymm _ (perRow b w k y)
    rw [sum_eq_zero (fun j hj => Nat.sub_eq_zero_of_le (le j hj))]
    exact Nat.zero_le _
  have s : total b w y = ∑ j ∈ b, (k + (w (y,j) - k)) :=
    sum_congr rfl (fun j hj => (Nat.add_sub_of_le (ge j hj).1).symm)
  rw [sum_add_distrib,sum_const_nat (m := k) (fun _ _ => rfl)] at s
  rw [s,Nat.add_sub_cancel_left]

/-- Balancing gives the matching upper bound on every slot choice. -/
theorem balancedUpper {k : ℕ} (bal : Balanced a b w k) {t : Finset (Y × J)}
    (sub : t ⊆ a ×ˢ b) (n : t.card ≤ b.card) :
    (∑ z ∈ t, w z) ≤ b.card*k + min b.card (excess a b w k) := by
  have low : ∀ z ∈ t, w z ≤ k+1 := by
    intro z hz
    obtain ⟨hy,hj⟩ := mem_product.mp (sub hz)
    rcases bal z.1 hy with le|ge
    · exact (le z.2 hj).trans (Nat.le_succ _)
    exact (ge z.2 hj).2
  have one := sum_le_sum (f := w) (g := fun _ => k+1) low
  rw [sum_const_nat (m := k+1) (fun _ _ => rfl),Nat.mul_succ] at one
  have two : (∑ z ∈ t, w z) ≤ ∑ z ∈ t, (k + (w z - k)) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const_nat (m := k) (fun _ _ => rfl)] at two
  have more := sum_le_sum_of_subset (f := fun z => w z - k) sub
  rw [balancedExcess a b w bal] at more
  change (∑ z ∈ t, (w z - k)) ≤ excess a b w k at more
  have := Nat.mul_le_mul_right k n
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared
