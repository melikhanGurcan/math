import IntervalCertificates.HiddenResidual

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type}

theorem allDrops (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :
    Can t ε s s.card h := ⟨s,∅,le_rfl,by simp,fun _ hi => Or.inl hi⟩

open Classical in
def cost (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :=
  Nat.find (show ∃ d, Can t ε s d h from ⟨s.card,allDrops t ε s h⟩)

variable {t : I → ℝ} {ε : ℝ} {s u : Finset I} {d h k : ℕ}

theorem attained (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :
    Can t ε s (cost t ε s h) h := by
  classical
  exact Nat.find_spec (show ∃ d, Can t ε s d h from ⟨s.card,allDrops t ε s h⟩)

theorem bound (ok : Can t ε s d h) : cost t ε s h ≤ d := by
  classical
  exact Nat.find_min' (show ∃ d, Can t ε s d h from ⟨s.card,allDrops t ε s h⟩) ok

theorem costIff : Can t ε s d h ↔ cost t ε s h ≤ d := by
  refine ⟨bound,fun h₁ => ?_⟩
  obtain ⟨b,c,v,w,f⟩ := attained t ε s h
  exact ⟨b,c,v.trans h₁,w,f⟩

theorem costMono (sub : u ⊆ s) : cost t ε u h ≤ cost t ε s h := by
  obtain ⟨b,c,v,w,f⟩ := attained t ε s h
  exact bound ⟨b,c,v,w,fun i hi => f i (sub hi)⟩

theorem costAnti (hk : h ≤ k) : cost t ε s k ≤ cost t ε s h := by
  obtain ⟨b,c,v,w,f⟩ := attained t ε s h
  exact bound ⟨b,c,v,w.trans hk,f⟩

def charge (t : I → ℝ) (ε : ℝ) (s : Finset I) (k n : ℕ) :=
  ∃ h, cost t ε s h + h*k = n

theorem someCharge (t : I → ℝ) (ε : ℝ) (s : Finset I) (k : ℕ) :
    ∃ n, charge t ε s k n := ⟨_,0,rfl⟩

open Classical in
def priced (t : I → ℝ) (ε : ℝ) (s : Finset I) (k : ℕ) :=
  Nat.find (someCharge t ε s k)

theorem paid (t : I → ℝ) (ε : ℝ) (s : Finset I) (k : ℕ) :
    ∃ h, cost t ε s h + h*k = priced t ε s k := by
  classical
  exact Nat.find_spec (someCharge t ε s k)

theorem pricedLe (t : I → ℝ) (ε : ℝ) (s : Finset I) (k h : ℕ) :
    priced t ε s k ≤ cost t ε s h + h*k := by
  classical
  exact Nat.find_min' (someCharge t ε s k) ⟨h,rfl⟩

theorem pricedMono (sub : u ⊆ s) : priced t ε u k ≤ priced t ε s k := by
  obtain ⟨h,e⟩ := paid t ε s k
  rw [← e]
  exact (pricedLe _ _ _ _ _).trans (Nat.add_le_add_right (costMono sub) _)

variable [DecidableEq I] {i : I}

theorem priceDrop (hi : i ∈ s) (left : ∀ j ∈ s, t i ≤ t j) :
    priced t ε s k ≤ priced t ε (s.erase i) k + 1 := by
  obtain ⟨h,e⟩ := paid t ε (s.erase i) k
  have h₁ : Can t ε s (cost t ε (s.erase i) h + 1) h :=
    (step hi left).mpr (Or.inl ⟨by omega,attained ..⟩)
  have := bound h₁
  have := pricedLe t ε s k h
  omega

theorem priceWindow (hi : i ∈ s) (left : ∀ j ∈ s, t i ≤ t j) :
    priced t ε s k ≤ priced t ε (beyond t ε s i) k + k := by
  obtain ⟨h,e⟩ := paid t ε (beyond t ε s i) k
  have h₁ : Can t ε s (cost t ε (beyond t ε s i) h) (h+1) :=
    (step hi left).mpr (Or.inr ⟨by omega,attained ..⟩)
  have := bound h₁
  have v := pricedLe t ε s k (h+1)
  rw [Nat.succ_mul] at v
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual
