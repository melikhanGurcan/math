import IntervalCertificates.HiddenMinmax

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type} {t : I → ℝ} {s p : Finset I} {ε : ℝ} {h k : ℕ}

/-- Equality before truncating subtraction, including when the optimum is zero. -/
def Tight (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) (p : Finset I) :=
  p ⊆ s ∧ p.card = cost t ε s h + h * load t ε p

theorem leastLoad (w : Tight t ε s h p) :
    saving t ε s h ≤ load t ε p := by
  have u := weakBound w.1 (atMost t ε p) (attained t ε s (h+1))
  rw [Nat.succ_mul] at u
  have := w.2
  unfold saving
  omega

theorem greatestLoad (w : Tight t ε s (h+1) p) :
    load t ε p ≤ saving t ε s h := by
  have u := weakBound w.1 (atMost t ε p) (attained t ε s h)
  have e := w.2
  rw [Nat.succ_mul] at e
  unfold saving
  omega

theorem betweenPrices (pos : 0 ≤ ε) (lo : saving t ε s (h+1) ≤ k)
    (hi : k ≤ saving t ε s h) :
    priced t ε s k = cost t ε s (h+1) + (h+1) * k := by
  apply le_antisymm (pricedLe ..)
  obtain ⟨j,u⟩ := paid t ε s k
  rw [← u]
  clear u
  let f := fun i => cost t ε s i + i*k
  have down (a b : ℕ) (ab : a ≤ b) (bh : b ≤ h+1) : f b ≤ f a := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      apply le_trans _ (ih (by omega))
      have := hi.trans (savingAnti pos (show r ≤ h by omega))
      have := saveEq t ε s r
      unfold f
      rw [Nat.succ_mul]
      omega
  rcases le_total j (h+1) with a|a
  · exact down j _ a le_rfl
  induction j,a using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    apply le_trans ih
    have := (savingAnti pos hr).trans lo
    have := saveEq t ε s r
    rw [Nat.succ_mul]
    omega

/-- Every integer price between successive savings is the actual
    maximum single-window load of a tight subset. -/
theorem spectrum (pos : 0 ≤ ε) :
    (∃ p, Tight t ε s (h+1) p ∧ load t ε p = k) ↔
      saving t ε s (h+1) ≤ k ∧ k ≤ saving t ε s h := by
  constructor
  · rintro ⟨p,w,rfl⟩
    exact ⟨leastLoad w,greatestLoad w⟩
  rintro ⟨lo,hi⟩
  obtain ⟨p,sub,cap,e⟩ := (pricePacking pos t s k).1
  rw [betweenPrices pos lo hi] at e
  have u := weakBound sub (atMost t ε p) (attained t ε s (h+1))
  have eq : load t ε p = k := by
    apply le_antisymm (loadLe cap)
    by_contra n
    have := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge n) (show 0 < h+1 by omega)
    omega
  exact ⟨p,⟨sub,by rw [eq,e]⟩,eq⟩

theorem sizeSpectrum (pos : 0 ≤ ε) (n : ℕ) :
    (∃ p, Tight t ε s (h+1) p ∧ p.card = n) ↔
      ∃ k, saving t ε s (h+1) ≤ k ∧ k ≤ saving t ε s h ∧
        cost t ε s (h+1) + (h+1)*k = n := by
  constructor
  · rintro ⟨p,w,rfl⟩
    exact ⟨_,leastLoad w,greatestLoad w,w.2.symm⟩
  rintro ⟨k,l,r,rfl⟩
  obtain ⟨p,w,e⟩ := (spectrum pos).mpr ⟨l,r⟩
  exact ⟨p,w,by rw [← e,w.2]⟩

/-- A smallest exact certificate for h also certifies h+1. -/
theorem shortest (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I) (h : ℕ) :
    ∃ p, Tight t ε s h p ∧ Tight t ε s (h+1) p ∧
      p.card = cost t ε s h + h * saving t ε s h ∧
      ∀ q, Tight t ε s h q → p.card ≤ q.card := by
  obtain ⟨p,sub,eq,a,b⟩ := adjacent pos t s h
  refine ⟨p,⟨sub,a⟩,⟨sub,b⟩,by rw [← eq,a],?_⟩
  intro q w
  rw [a,eq,w.2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left h (leastLoad w)) _

end
end IntervalCertificates.Acoustic.Hidden.Residual
