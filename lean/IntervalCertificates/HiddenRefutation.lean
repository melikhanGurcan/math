import IntervalCertificates.HiddenSpectrum
import IntervalCertificates.HiddenFinite

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section
variable {I : Type} {t : I → ℝ} {s p : Finset I} {ε : ℝ} {h d k : ℕ}

/-- A strict inequality need only rule out the requested drop budget. -/
def RulesOut (t : I → ℝ) (ε : ℝ) (s : Finset I) (d h : ℕ) (p : Finset I) :=
  p ⊆ s ∧ d + h * load t ε p < p.card

theorem refutationPrice (pos : 0 ≤ ε) (no : ¬ Can t ε s d h) :
    d + h * saving t ε s h < priced t ε s (saving t ε s h) := by
  rw [priceEq pos]
  exact Nat.add_lt_add_right (lt_of_not_ge (fun g => no (costIff.mpr g))) _

theorem rulesPrice (pos : 0 ≤ ε) (a : RulesOut t ε s d h p) :
    d + h * load t ε p < priced t ε s (load t ε p) :=
  a.2.trans_le ((pricePacking pos t s _).2 p a.1 (atMost t ε p))

theorem trim (pos : 0 ≤ ε) (a : d + h*k < priced t ε s k) :
    ∃ p, RulesOut t ε s d h p ∧ p.card = d + h*k + 1 ∧ load t ε p ≤ k := by
  obtain ⟨q,u,c,e⟩ := (pricePacking pos t s k).1
  obtain ⟨p,_,v,m⟩ := exists_subsuperset_card_eq (empty_subset q)
    (show (∅ : Finset I).card ≤ d + h*k + 1 by simp) (by omega)
  have b : load t ε p ≤ k := loadLe (fun x =>
    (card_le_card (filter_subset_filter _ v)).trans (c x))
  have := Nat.mul_le_mul_left h b
  exact ⟨p,⟨v.trans u,by omega⟩,m,b⟩

/-- Find the first price with a strict violation. Trim a maximum packing
    at that price down to one more than the allowed number of hits.
    This minimizes size among all strict certificates for the budget. -/
theorem shortestRefutation (pos : 0 ≤ ε) (no : ¬ Can t ε s d h) :
    ∃ (k : ℕ) (p : Finset I), k ≤ saving t ε s h ∧
      d + h*k < priced t ε s k ∧ (∀ j, d + h*j < priced t ε s j → k ≤ j) ∧
      RulesOut t ε s d h p ∧ load t ε p = k ∧ p.card = d + h*k + 1 ∧
      ∀ q, RulesOut t ε s d h q → p.card ≤ q.card := by
  classical
  have ex : ∃ j, d + h*j < priced t ε s j := ⟨_,refutationPrice pos no⟩
  let k := Nat.find ex
  have high : d + h*k < priced t ε s k := Nat.find_spec ex
  have first (j : ℕ) (e : d + h*j < priced t ε s j) : k ≤ j := Nat.find_min' ex e
  obtain ⟨p,a,m,b⟩ := trim pos high
  refine ⟨k,p,first _ (refutationPrice pos no),high,first,a,
    le_antisymm b (first _ (rulesPrice pos a)),m,?_⟩
  intro q w
  have := Nat.mul_le_mul_left h (first _ (rulesPrice pos w))
  have := w.2
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual
