import IntervalCertificates.GroupOptimum
import IntervalCertificates.BudgetResources

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget
noncomputable section

/-- Number of edges in a complete graph. -/
def pairs (z : ℕ) := z*(z-1)/2

def active (n t k : ℕ) :=
  if k = 0 then 0 else
    max (max (n-1 + pairs (2*k-1)) (k*(n-k) + pairs k))
      (if t ≤ 2*k+1 then pairs (min n (2*k+1)) else 0)

def spare (n t k : ℕ) := max (max (t-1) (pairs (t-1))) (active n t k)

def PhysicalAt (n N M g : ℕ) (d f : Bool → ℕ) (K : ℕ → Prop) (sh : Bool → Fin N → ℝ) :=
  ∃ (a : ℕ → Isolated.Group) (s : Schedule (Site g a) n N g),
    Fintype.card (Site g a) = M ∧ s.shift = sh ∧ ∀ q, Budget.Feasible s.room d f q ↔ K q

variable {n N M r g k : ℕ} {d f : Bool → ℕ} {K : ℕ → Prop}
  {x m : ℕ → ℕ} {sh : Bool → Fin N → ℝ}

theorem transfer (hn : 2 ≤ n) (hN : n ≤ N) (hg : 0 < g)
    (small : ∀ y i, |sh y i| < 1) :
    PhysicalAt n N M g d f K sh ↔ Realized n N M (cap d) (cap f) g K := by
  constructor
  · rintro ⟨b,s,tot,_,eq⟩
    let a (i : ℕ) := if h : i < g then statistics s.room ⟨i,h⟩ else ⟨0,0,0⟩
    refine ⟨a,?_,?_,?_⟩
    · intro i hi
      simp only [a,dif_pos hi]
      exact s.graphOf _
    · rw [← Fin.sum_univ_eq_sum_range]
      simp only [a,dif_pos (Fin.isLt _)]
      change (∑ j : Fin g, (univ.filter fun i : Site g b => s.tag i = j).card) = _
      rw [sum_card_fiberwise_eq_card_filter]
      simpa using tot
    · intro q
      rw [← eq,s.exactCounts,tot]
      constructor
      · rintro ⟨i,hi,h⟩
        simp only [a,dif_pos hi] at h
        exact ⟨⟨i,hi⟩,h⟩
      rintro ⟨j,h⟩
      refine ⟨_,j.isLt,?_⟩
      simp only [a,dif_pos j.isLt]
      exact h
  rintro ⟨a,graphs,total,eq⟩
  obtain ⟨s,noise,st⟩ := install hn hN hg graphs sh small
  have tot := (siteTotal a g).trans total
  refine ⟨a,s,tot,noise,?_⟩
  intro q
  rw [s.exactCounts,tot,← eq]
  change (∃ j : Fin g, Fits N M (cap d) (cap f) (statistics s.room j) q) ↔ _
  simp only [st]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val,j.isLt,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩

/-- Conditional on the two stated extremal graph inputs, the formula
    is equivalent to existence at each prescribed group count and
    each admitted perturbation. -/
theorem scheduleCriterion (hN : n ≤ N) (hg : 0 < g) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m)
    (size : ∀ i < r, cap d + m i ≤ M) (pos : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n)
    (hk : k = N-cap f-barrier N M (cap f) (cap d) r x m-1)
    (pay : (∑ i ∈ range r, m i) ≤ M) :
    let v := N-cap f-cap d
    let u := spare n v k
    let q := active n v k
    Bound n v k u q → Supply n v k u q →
      (PhysicalAt n N M g d f (Desired r (cap d) x m) sh ↔
        optimum r M (cap d) q u m ≤ g) := by
  intro v u q ext s
  rw [transfer (pos.trans hn) hN hg small]
  exact criterion t size pos hn hk ext s pay

end
end IntervalCertificates.Acoustic.Capacity
