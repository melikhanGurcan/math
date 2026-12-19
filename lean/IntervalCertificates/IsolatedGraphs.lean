import IntervalCertificates.IsolatedRuns

namespace IntervalCertificates.Acoustic.Isolated
open Finset Budget

/-- A realization by a simple graph on labels 0 through n−1,
    with possibly unused labels. -/
def Graph (n : ℕ) (a : Group) : Prop :=
  ∃ (f : ℕ → Finset ℕ) (T : Finset ℕ),
    (∀ i < a.m, (f i).card = 2) ∧
    (∀ i < a.m, ∀ j < a.m, f i = f j → i = j) ∧
    (range a.m).biUnion f ⊆ range n ∧
    ((range a.m).biUnion f).card = a.v ∧
    MaximalPairs f (range a.m) T ∧ T.card = a.ν

theorem graphValid {n : ℕ} {a : Group} (h : Graph n a) : Valid n a := by
  obtain ⟨f,T,sz,_,sub,v,Tm,card⟩ := h
  have b := twoSlots f (range a.m) fun i hi => (sz i (mem_range.mp hi)).le
  have u := card_le_card sub
  rw [v,card_range] at b u
  refine ⟨u,b,fun pos => ?_⟩
  have e := sz 0 (by omega)
  have pack : Packed f {0} := by simp [Packed,e]
  have := Tm.2.2 {0} (singleton_subset_iff.mpr (mem_range.mpr (by omega))) pack
  rw [card_singleton,card] at this
  exact this

/-- A separate leaf per edge. Edges after the first l share the last centre. -/
def edge (l i : ℕ) : Finset ℕ :=
  {min i (l-1),l+i}

theorem edgeLabels {l k : ℕ} (pos : 1 ≤ l) (enough : l ≤ k) :
    (range k).biUnion (edge l) = range (l+k) := by
  ext b
  simp only [mem_biUnion,mem_range,edge,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,h⟩
    omega
  intro h
  by_cases e : b < l
  · exact ⟨b,by omega,.inl (by omega)⟩
  exact ⟨b-l,by omega,.inr (by omega)⟩

theorem packedUpper {l : ℕ} (pos : 1 ≤ l) (U : Finset ℕ) (h : Packed (edge l) U) :
    U.card ≤ l := by
  have sub : U.biUnion (edge l) ⊆ range l ∪ U.image (fun i => l+i) := by
    intro b hb
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hb
    simp only [edge,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact mem_union_left _ (mem_range.mpr (by omega))
    exact mem_union_right _ (mem_image_of_mem _ hi)
  have u := (card_le_card sub).trans (card_union_le ..)
  unfold Packed at h
  rw [h,card_range] at u
  have x : (U.image (fun i => l+i)).card ≤ U.card := card_image_le
  omega

/-- k edges cover exactly t vertices and have a maximum matching of
    t−k edges. The realization is a star forest on ordinary labels. -/
theorem forest {t k n : ℕ} (hn : t ≤ n) (hi : k < t) (lo : t ≤ 2*k) :
    Graph n ⟨k,t,t-k⟩ := by
  let l := t-k
  have pos : 1 ≤ l := by unfold l; omega
  have low : l ≤ k := by unfold l; omega
  have eq : l+k = t := by unfold l; omega
  refine ⟨edge l,range l,?_,?_,?_,?_,⟨?_,?_,?_⟩,card_range l⟩
  · intro i _
    unfold edge
    rw [card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  · intro i _ j _ h
    have e : l+i ∈ edge l j := h ▸ (by simp [edge] : l+i ∈ edge l i)
    simp only [edge,mem_insert,mem_singleton] at e
    omega
  · change (range k).biUnion (edge l) ⊆ range n
    rw [edgeLabels pos low,eq]
    exact range_mono hn
  · change ((range k).biUnion (edge l)).card = t
    rw [edgeLabels pos low,card_range,eq]
  · exact range_mono low
  · unfold Packed
    rw [edgeLabels pos le_rfl,card_range,card_range]
    omega
  · rw [card_range]
    exact fun U _ h => packedUpper pos U h

end IntervalCertificates.Acoustic.Isolated
