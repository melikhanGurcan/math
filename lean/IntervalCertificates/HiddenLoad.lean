import IntervalCertificates.HiddenIncrement

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type}

theorem trivialCapacity (t : I → ℝ) (ε : ℝ) (p : Finset I) :
    ∃ k, Capacity t ε p k := ⟨p.card,fun _ => card_le_card (filter_subset ..)⟩

open Classical in
/-- Maximum load in any one closed window, over all real centres. -/
def load (t : I → ℝ) (ε : ℝ) (p : Finset I) :=
  Nat.find (trivialCapacity t ε p)

variable {t : I → ℝ} {ε : ℝ} {s p : Finset I} {d h k : ℕ}

theorem atMost (t : I → ℝ) (ε : ℝ) (p : Finset I) : Capacity t ε p (load t ε p) := by
  classical
  exact Nat.find_spec (trivialCapacity t ε p)

theorem loadLe (w : Capacity t ε p k) : load t ε p ≤ k := by
  classical
  exact Nat.find_min' (trivialCapacity t ε p) w

theorem densest (t : I → ℝ) (ε : ℝ) (p : Finset I) :
    ∃ x, (stripe t p x ε).card = load t ε p := by
  by_contra h
  have u (x : ℝ) : (stripe t p x ε).card < load t ε p :=
    lt_of_le_of_ne (atMost t ε p x) (fun e => h ⟨x,e⟩)
  have w := loadLe (t := t) (ε := ε) (p := p) (k := load t ε p - 1)
    (fun x => by have := u x; omega)
  have := u 0
  omega

theorem weakBound (sub : p ⊆ s) (cap : Capacity t ε p k) (ok : Can t ε s d h) :
    p.card ≤ d + h*k := by
  classical
  obtain ⟨b,c,u,v,w⟩ := ok
  have cover : p ⊆ b ∪ c.biUnion (fun x => stripe t p x ε) := by
    intro i hi
    rcases w i (sub hi) with e|⟨x,hx,r⟩
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_filter.mpr ⟨hi,by rwa [abs_sub_comm]⟩⟩)
  apply (card_le_card cover).trans
  apply le_trans (card_union_le ..)
  apply Nat.add_le_add u
  calc
    _ ≤ ∑ x ∈ c, (stripe t p x ε).card := card_biUnion_le
    _ ≤ ∑ _x ∈ c, k := sum_le_sum (fun x _ => cap x)
    _ = c.card*k := by simp
    _ ≤ h*k := Nat.mul_le_mul_right k v

theorem lower (t : I → ℝ) (ε : ℝ) (h : ℕ) (sub : p ⊆ s) :
    p.card - h * load t ε p ≤ cost t ε s h := by
  have := weakBound sub (atMost t ε p) (attained t ε s h)
  omega

/-- The price equals the largest size of a subset whose every window
    contains at most k members. -/
theorem pricePacking (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (k : ℕ) :
    (∃ p ⊆ s, Capacity t ε p k ∧ p.card = priced t ε s k) ∧
    ∀ p ⊆ s, Capacity t ε p k → p.card ≤ priced t ε s k := by
  classical
  obtain ⟨p,h,c,e,_⟩ := increments pos t s k
  refine ⟨⟨p,h,c,e⟩,?_⟩
  intro p sub cap
  obtain ⟨j,v⟩ := paid t ε s k
  rw [← v]
  exact weakBound sub cap (attained ..)

end
end IntervalCertificates.Acoustic.Hidden.Residual
