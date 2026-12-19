import IntervalCertificates.IsolatedGraphs

namespace IntervalCertificates.Acoustic.Isolated
open Finset Budget

/-- Start with k edges and add selected cross edges from the last
    centre. The number of centres stays fixed. -/
def leaves (k i : ℕ) := if i < k then i else i-k
def crossed (l k i : ℕ) : Finset ℕ :=
  {min i (l-1),l+leaves k i}

theorem sameLabels {l k a : ℕ} (pos : 1 ≤ l) (enough : l ≤ a) (hi : a ≤ k) :
    (range a).biUnion (crossed l k) = range (l+a) := by
  rw [← edgeLabels pos enough]
  ext x
  simp only [mem_biUnion,mem_range]
  constructor <;> rintro ⟨i,hi',h⟩ <;> exact ⟨i,hi',by
    simpa only [crossed,edge,leaves,if_pos (show i < k by omega)] using h⟩

theorem crossSimple {l k m : ℕ} (pos : 1 ≤ l) (lo : l ≤ k) (hi : m < l+k)
    (i : ℕ) (ii : i < m) (j : ℕ) (jj : j < m)
    (eq : crossed l k i = crossed l k j) : i = j := by
  have a : l+leaves k i ∈ crossed l k j := by rw [←eq]; simp [crossed]
  have b : min i (l-1) ∈ crossed l k j := by rw [←eq]; simp [crossed]
  simp only [crossed,mem_insert,mem_singleton] at a b
  have c : leaves k i = leaves k j := by omega
  have d : min i (l-1) = min j (l-1) := by omega
  unfold leaves at c
  split at c <;> split at c <;> omega

theorem crossUpper {l k : ℕ} (pos : 1 ≤ l) (U : Finset ℕ)
    (h : Packed (crossed l k) U) : U.card ≤ l := by
  have sub : U.biUnion (crossed l k) ⊆ range l ∪ U.image (fun i => l+leaves k i) := by
    intro b hb
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hb
    simp only [crossed,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact mem_union_left _ (mem_range.mpr (by omega))
    exact mem_union_right _ (mem_image_of_mem _ hi)
  have u := (card_le_card sub).trans (card_union_le ..)
  unfold Packed at h
  rw [h,card_range] at u
  have x : (U.image (fun i => l+leaves k i)).card ≤ U.card := card_image_le
  omega

theorem crossLabels {l k m : ℕ} (pos : 1 ≤ l) (lo : l ≤ k) (mid : k ≤ m)
    (hi : m < l+k) : (range m).biUnion (crossed l k) = range (l+k) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,ii,h⟩ := mem_biUnion.mp hx
    have := mem_range.mp ii
    simp only [crossed,mem_insert,mem_singleton] at h
    apply mem_range.mpr
    unfold leaves at h
    split at h <;> omega
  rw [← sameLabels pos lo le_rfl]
  intro x hx
  obtain ⟨i,ii,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,range_mono mid ii,h⟩

theorem crossGraph {t k m n : ℕ} (hn : t ≤ n) (hi : m < t)
    (mid : k ≤ m) (lo : t ≤ 2*k) :
    Graph n ⟨m,t,t-k⟩ := by
  let l := t-k
  have pos : 1 ≤ l := by unfold l; omega
  have low : l ≤ k := by unfold l; omega
  have eq : l+k = t := by unfold l; omega
  have upper : m < l+k := by omega
  have labels := crossLabels pos low mid upper
  refine ⟨crossed l k,range l,?_,crossSimple pos low upper,?_,?_,⟨?_,?_,?_⟩,card_range l⟩
  · intro i _
    unfold crossed
    rw [card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  · change (range m).biUnion (crossed l k) ⊆ range n
    rw [labels,eq]
    exact range_mono hn
  · change ((range m).biUnion (crossed l k)).card = t
    rw [labels,card_range,eq]
  · exact range_mono (low.trans mid)
  · unfold Packed
    rw [sameLabels pos le_rfl low,card_range,card_range]
    omega
  · rw [card_range]
    exact fun U _ h => crossUpper pos U h

end IntervalCertificates.Acoustic.Isolated
