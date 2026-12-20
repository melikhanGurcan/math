import IntervalCertificates.GroupFill
import IntervalCertificates.GroupAnchoredExamples
import IntervalCertificates.GroupReservoir

namespace IntervalCertificates.Acoustic.Capacity.Greedy
open Finset Isolated Fill Construction Anchored
noncomputable section

/-- With no drops, the second graph on n labels must contribute at most
    the single count ceil(n/2). Its sites belong to the final catalogue. -/
def Good (n : ℕ) (A : Edges) : Prop :=
  A ⊆ (range n).powersetCard 2 ∧
    Safe n ((n+1)/2+A.card) 0 0 (fun q => q = (n+1)/2) A

variable {A B : Edges} {n : ℕ}

theorem safeTest (allowed : A ⊆ (range n).powersetCard 2) :
    Good n A ↔ (verts A).card < n ∨ A.card = (n+1)/2 := by
  have gr := validProfile allowed
  have dv : (verts A).card ≤ 2*A.card := (graphValid gr).2.1
  constructor
  · intro ok
    by_cases z : (verts A).card < n
    · exact Or.inl z
    have full : n-0-0 ≤ (profile A).v := by simp [profile]; omega
    have h := reaches (N := n) (F := 0) (D := 0) gr full
    refine Or.inr (ok.2 A.card (Anchored.interval.mpr ⟨full,?_,by omega,?_⟩))
    · simpa [profile] using h
    · simp [profile]
  intro t
  refine ⟨allowed, fun q hit => ?_⟩
  rw [Anchored.interval] at hit
  simp only [start,profile] at hit
  omega

/-- A minimum cover supplies exactly the target, at every larger total. -/
theorem minimumCover (pos : 2 ≤ n) :
    ∃ A : Edges, Good n A ∧ (verts A).card = n ∧ A.card = (n+1)/2 ∧
    (∀ s ≥ A.card, ∀ q, Fits n s 0 0 (profile A) q ↔ q = (n+1)/2) ∧
    ∀ B, A ⊆ B → Good n B → A = B := by
  let A := seed n (n/2)
  have valid : A ⊆ (range n).powersetCard 2 := by
    intro i h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact seedMember (by omega) le_rfl (mem_range.mp m)
  have hv : (verts A).card = n := by
    unfold verts A
    rw [seedLabels (by omega) (by omega),card_range]
  have small : A.card ≤ n-n/2 := seedSmall .. 
  have two : (verts A).card ≤ 2*A.card := (graphValid (validProfile valid)).2.1
  have card : A.card = (n+1)/2 := by omega
  refine ⟨A,(safeTest valid).mpr (.inr card),hv,card,?_,?_⟩
  · intro s hs q
    have h := reaches (N := n) (F := 0) (D := 0) (validProfile valid)
      (by simp [profile,hv])
    rw [Anchored.interval]
    simp only [profile,start] at h ⊢
    omega
  intro B sub ok
  have z := (safeTest ok.1).mp ok
  have f : (verts A).card ≤ (verts B).card :=
    card_le_card (biUnion_subset_biUnion_of_subset_left id sub)
  exact eq_of_subset_of_card_le sub (by omega)

theorem clique (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : Edges, Good n A ∧ A.card = pairs (n-1) := by
  let C := (range (n-1)).powersetCard 2
  have h : verts C ⊆ range (n-1) := by
    intro i m
    obtain ⟨e,a,z⟩ := mem_biUnion.mp m
    exact (mem_powersetCard.mp a).1 z
  have w : C ⊆ (range n).powersetCard 2 := by
    intro e m
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨sub.trans (range_mono (by omega)),sz⟩
  refine ⟨C,(safeTest w).mpr (.inl ?_),?_⟩
  · have := (card_le_card h).trans_eq (card_range _)
    omega
  · unfold C
    rw [cliqueCount,card_range]

theorem bound (ok : Good n A) : A.card ≤ max ((n+1)/2) (pairs (n-1)) := by
  rcases (safeTest ok.1).mp ok with h | h
  · have e : A.card ≤ pairs (verts A).card := simpleCost (validProfile ok.1)
    exact e.trans ((pairsMono (by omega : (verts A).card ≤ n-1)).trans (le_max_right ..))
  omega

/-- For every proposed factor k a maximal acceptable choice can be
    beaten by a factor strictly greater than k. -/
theorem unbounded (k : ℕ) : ∃ n A B, Good n A ∧
    (∀ T, A ⊆ T → Good n T → A = T) ∧ Good n B ∧ k*A.card < B.card := by
  let n := 2*k+6
  obtain ⟨A,a,_,m,_,locked⟩ := minimumCover (by unfold n; omega : 2 ≤ n)
  obtain ⟨B,b,t⟩ := clique n (by unfold n; omega)
  refine ⟨n,A,B,a,locked,b,?_⟩
  rw [m,t]
  have l : (n+1)/2 = k+3 := by unfold n; omega
  have p : n-1 = 2*k+5 := by unfold n; omega
  rw [l,p]
  unfold pairs
  rw [show 2*k+5-1 = 2*k+4 by omega]
  rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
  have h : k*(k+3)*2+1 < (2*k+5)*(2*k+4) := by nlinarith
  omega

end
end IntervalCertificates.Acoustic.Capacity.Greedy
