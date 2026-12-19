import IntervalCertificates.BudgetRelabel
import IntervalCertificates.IsolatedSharp

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

variable {g n N M : ℕ} {a : ℕ → Isolated.Group}

theorem siteTotal (a : ℕ → Isolated.Group) (g : ℕ) :
    Fintype.card (Site g a) = ∑ j ∈ range g, (a j).m := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold Site
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Construct a schedule from an arbitrary list of simple graphs, using
    precisely one site per edge. No restriction on isolated labels. -/
theorem install (hn : 2 ≤ n) (hN : n ≤ N) (hg : 0 < g)
    (graphs : ∀ j < g, Isolated.Graph n (a j))
    (sh : Bool → Fin N → ℝ) (small : ∀ y x, |sh y x| < 1) :
    ∃ s : Schedule (Site g a) n N g, s.shift = sh ∧
      ∀ j : Fin g, statistics s.room j = a j.val := by
  have allG (j : Fin g) := graphs j.val j.isLt
  unfold Isolated.Graph at allG
  choose f T size uniq sub num pack cnt using allG
  choose x y lt last pairs using Site.endpoints size sub hN
  have simple (i k : Site g a) (j : i.1 = k.1) (u : x i = x k) (v : y i = y k) :
      i = k := by
    apply Site.unique j
    have h : f i.1 i.idx = f k.1 k.idx := by rw [pairs,pairs,u,v]
    have hl : k.idx < (a i.1.val).m := by rw [j]; exact k.2.isLt
    apply uniq i.1 _ i.2.isLt _ hl
    rw [← j] at h
    exact h
  let s := place hn hN hg x y (fun i => i.1) lt last simple sh small
  have ht : ∀ i : Site g a, s.room.tag i = i.1 := fun _ => rfl
  refine ⟨s,rfl,?_⟩
  intro j
  have eq := Site.bandImage ht j
  have inj := Site.bandInj ht j
  have keep (i : Site g a) (h : i ∈ band s.room j) :
      (edge s.room i).image Fin.val = f j i.idx := by
    have u := (ht i).symm.trans (mem_filter.mp h).2
    rw [← u,pairs]
    change (insert (x i) {y i} : Finset (Fin N)).image Fin.val = _
    rw [image_insert,image_singleton]
  have m : (band s.room j).card = (a j.val).m := by
    rw [← card_image_of_injOn inj,eq,card_range]
  have v : ((band s.room j).biUnion (edge s.room)).card = (a j.val).v := by
    rw [imageLabels keep,eq,num]
  have p : MaximalPairs (f j) ((band s.room j).image Site.idx) (T j) := by
    rw [eq]
    exact pack j
  have nu := (transferPairs keep inj (maxMatching s.room j) p).trans (cnt j)
  unfold statistics
  rw [m,v,nu]

variable {d f : Bool → ℕ} {K : ℕ → Prop}

/-- Any graph realization of the budget intervals lifts to the actual
    arrival equations with the same total number of distinct positions. -/
theorem liftCounts (hn : 2 ≤ n) (hN : n ≤ N)
    (h : Isolated.Realizes n N M (cap d) (cap f) K)
    (sh : Bool → Fin N → ℝ) (small : ∀ y x, |sh y x| < 1) :
    ∃ (g : ℕ) (a : ℕ → Isolated.Group) (s : Schedule (Site g a) n N g),
      Fintype.card (Site g a) = M ∧ Function.Injective s.pos ∧ s.shift = sh ∧
      ∀ q, Feasible s.room d f q ↔ K q := by
  obtain ⟨g,a,hg,graphs,total,eq⟩ := h
  obtain ⟨s,noise,st⟩ := install hn hN hg graphs sh small
  have tot := (siteTotal a g).trans total
  refine ⟨g,a,s,tot,s.uniqueSites,noise,?_⟩
  intro q
  rw [s.exactCounts,tot,← eq]
  change (∃ j : Fin g, Isolated.Fits N M (cap d) (cap f) (statistics s.room j) q) ↔ _
  simp only [st]
  constructor
  · rintro ⟨j,k⟩
    exact ⟨j.val,j.isLt,k⟩
  · rintro ⟨i,hi,k⟩
    exact ⟨⟨i,hi⟩,k⟩

end
end IntervalCertificates.Acoustic.Budget
