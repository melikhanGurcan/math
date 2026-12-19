import IntervalCertificates.TimingSpread

namespace IntervalCertificates.Acoustic.Consensus
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

/-- Each site contributes a closed interval, possibly empty.
    No condition is imposed on the sites outside the selected set. -/
def Hits (l u : I → ℝ) (d : ℝ) : Finset I :=
  univ.filter fun i => l i ≤ d ∧ d ≤ u i

theorem hitIff (l u : I → ℝ) (d : ℝ) (i : I) :
    i ∈ Hits l u d ↔ l i ≤ d ∧ d ≤ u i := by
  simp [Hits]

/-- A nonempty pattern at a real displacement is contained in one
    at a left endpoint. Compatible sets may only grow at that endpoint. -/
theorem dominate (l u : I → ℝ) (d : ℝ) (hn : (Hits l u d).Nonempty) :
    ∃ k ∈ Hits l u d, Hits l u d ⊆ Hits l u (l k) := by
  obtain ⟨k,hk,e⟩ := exists_max_image (Hits l u d) l hn
  refine ⟨k,hk,?_⟩
  intro i hi
  exact (hitIff ..).mpr ⟨e i hi,le_trans ((hitIff ..).mp hk).1 ((hitIff ..).mp hi).2⟩

/-- Count only solutions retaining the required labels, and allow
    any number of other labels as long as the total quota is met. -/
theorem requiredScan (l u : I → ℝ) (M : Finset I) (b : ℕ) (pos : 0 < b) :
    (∃ d, M ⊆ Hits l u d ∧ b ≤ (Hits l u d).card) ↔
      ∃ k, M ⊆ Hits l u (l k) ∧ b ≤ (Hits l u (l k)).card := by
  constructor
  · rintro ⟨d,h,c⟩
    obtain ⟨k,_,e⟩ := dominate l u d (card_pos.mp (pos.trans_le c))
    exact ⟨k,h.trans e,c.trans (card_le_card e)⟩
  · rintro ⟨k,h,c⟩
    exact ⟨l k,h,c⟩

/-- The two timing errors of each labelled event are bounded by r.
    The event must use the same displacement as every retained event. -/
def Fit (p q : I → ℝ) (M : Finset I) (b : ℕ) (r : ℝ) : Prop :=
  ∃ s : Finset I, M ⊆ s ∧ b ≤ s.card ∧ ∃ d, ∀ i ∈ s, Aligned (p i) (q i) d r

def spanSet (a : I → ℝ) (i j : I) : Finset I :=
  univ.filter fun k => a i ≤ a k ∧ a k ≤ a j

/-- Exact finite characterization, also for ties and repeated labels. -/
theorem spanIff (p q : I → ℝ) (M : Finset I) (b : ℕ) (pos : 0 < b) (r : ℝ) :
    Fit p q M b r ↔ ∃ i j, M ⊆ spanSet (q-p) i j ∧
      b ≤ (spanSet (q-p) i j).card ∧ (q-p) j - (q-p) i ≤ 4*r := by
  constructor
  · rintro ⟨s,m,c,d,h⟩
    have ne := card_pos.mp (pos.trans_le c)
    obtain ⟨i,hi,lo⟩ := exists_min_image s (q-p) ne
    obtain ⟨j,hj,up⟩ := exists_max_image s (q-p) ne
    have sub : s ⊆ spanSet (q-p) i j := fun k hk =>
      mem_filter.mpr ⟨mem_univ _,lo k hk,up k hk⟩
    refine ⟨i,j,m.trans sub,c.trans (card_le_card sub),?_⟩
    have a := ((alignedIff ..).mp (h i hi)).2
    have z := ((alignedIff ..).mp (h j hj)).1
    simp only [Pi.sub_apply]
    linarith
  · rintro ⟨i,j,m,c,h⟩
    refine ⟨_,m,c,(q-p) j - 2*r,?_⟩
    intro k hk
    obtain ⟨_,a,z⟩ := mem_filter.mp hk
    apply (alignedIff ..).mpr
    simp only [Pi.sub_apply] at a z h ⊢
    constructor <;> linarith

/-- The smallest radius is an attained difference of two observed
    lags divided by four. No search over a real error grid is needed. -/
theorem optimalPair (p q : I → ℝ) (M : Finset I) (b : ℕ) (pos : 0 < b)
    (hi : b ≤ Fintype.card I) :
    ∃ i j, ∀ r : ℝ, Fit p q M b r ↔ ((q-p) j - (q-p) i)/4 ≤ r := by
  let S := (univ : Finset (I × I)).filter fun z =>
    M ⊆ spanSet (q-p) z.1 z.2 ∧ b ≤ (spanSet (q-p) z.1 z.2).card
  have ne : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨a,_,lo⟩ := exists_min_image univ (q-p) ne
  obtain ⟨c,_,up⟩ := exists_max_image univ (q-p) ne
  have u : univ ⊆ spanSet (q-p) a c :=
    fun k hk => mem_filter.mpr ⟨hk,lo _ hk,up _ hk⟩
  have en : S.Nonempty := ⟨(a,c),mem_filter.mpr
    ⟨mem_univ _,(subset_univ _).trans u,le_trans (by rw [card_univ]; exact hi) (card_le_card u)⟩⟩
  obtain ⟨z,hz,minimal⟩ := exists_min_image S (fun y => (q-p) y.2 - (q-p) y.1) en
  obtain ⟨_,m,e⟩ := mem_filter.mp hz
  refine ⟨z.1,z.2,fun r => (spanIff p q M b pos r).trans ?_⟩
  constructor
  · rintro ⟨i,j,h,bg,d⟩
    have w : (q-p) z.2 - (q-p) z.1 ≤ (q-p) j - (q-p) i :=
      minimal (i,j) (mem_filter.mpr ⟨mem_univ _,h,bg⟩)
    linarith
  · exact fun h => ⟨_,_,m,e,by linarith⟩
end
end IntervalCertificates.Acoustic.Consensus
