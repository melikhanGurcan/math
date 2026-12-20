import IntervalCertificates.SharedCenter

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared
open Finset
noncomputable section
variable {I : Type}

/-- Each index has its own closed interval of allowable centres. -/
def Serves (l r : I → ℝ) (s : Finset I) (d : ℕ) (c : Finset ℝ) :=
  ∃ a : Finset I, a.card ≤ d ∧
    ∀ i ∈ s, i ∈ a ∨ ∃ x ∈ c, l i ≤ x ∧ x ≤ r i

def Quota (l r : I → ℝ) (s u : Finset I) (d e h : ℕ) :=
  ∃ c : Finset ℝ, c.card ≤ h ∧ Serves l r s d c ∧ Serves l r u e c

variable {l r : I → ℝ} {s u : Finset I} {d e h : ℕ}
  {i : I} {x y : ℝ} {c : Finset ℝ}

theorem asIntervals (t : I → ℝ) (ε : ℝ) (s u : Finset I) (d e h : ℕ) :
    Joint t ε s u d e h ↔ Quota (fun i => t i - ε) (fun i => t i + ε) s u d e h := by
  have eq (i : I) (x : ℝ) : |t i - x| ≤ ε ↔ t i - ε ≤ x ∧ x ≤ t i + ε := by
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [Joint,Quota,Serves,eq]
  constructor
  · rintro ⟨a,b,c,w,v,hc,f,g⟩
    exact ⟨c,hc,⟨a,w,f⟩,b,v,g⟩
  rintro ⟨c,hc,⟨a,w,f⟩,b,v,g⟩
  exact ⟨a,b,c,w,v,hc,f,g⟩

theorem swap : Quota l r s u d e h ↔ Quota l r u s e d h := by
  simp only [Quota,and_comm]

def later (l : I → ℝ) (s : Finset I) (y : ℝ) := s.filter fun j => y < l j

theorem retain (w : Serves l r s d c) (le : x ≤ y) :
    Serves l r (later l s y) d (c.erase x) := by
  obtain ⟨a,ha,f⟩ := w
  refine ⟨a,ha,?_⟩
  intro j hj
  obtain ⟨m,lt⟩ := mem_filter.mp hj
  rcases f j m with b|⟨z,hz,v,w⟩
  · exact Or.inl b
  exact Or.inr ⟨z,mem_erase.mpr ⟨(lt_of_le_of_lt le (lt_of_lt_of_le lt v)).ne',hz⟩,v,w⟩

theorem extend (w : Serves l r (later l s y) d c) (least : ∀ j ∈ s, y ≤ r j) :
    Serves l r s d (insert y c) := by
  obtain ⟨a,ha,f⟩ := w
  refine ⟨a,ha,?_⟩
  intro j hj
  by_cases late : y < l j
  · rcases f j (mem_filter.mpr ⟨hj,late⟩) with b|⟨z,hz,v,w⟩
    · exact Or.inl b
    exact Or.inr ⟨z,mem_insert_of_mem hz,v,w⟩
  exact Or.inr ⟨_,mem_insert_self ..,le_of_not_gt late,least j hj⟩

variable [DecidableEq I]

/-- A pair of quota tests reduces to smaller pairs. Use swap when a
    smallest right endpoint belongs to the second receiver. -/
theorem step (hi : i ∈ s) (least : ∀ j ∈ s ∪ u, r i ≤ r j) :
    Quota l r s u d e h ↔
    (0 < d ∧ Quota l r (s.erase i) u (d-1) e h) ∨
    (0 < h ∧ Quota l r (later l s (r i)) (later l u (r i)) d e (h-1)) := by
  constructor
  · rintro ⟨c,hc,⟨a,ha,f⟩,g⟩
    rcases f i hi with drop|⟨x,hx,_,le⟩
    · have := card_pos.mpr ⟨i,drop⟩
      refine Or.inl ⟨by omega,c,hc,⟨a.erase i,?_,?_⟩,g⟩
      · rw [card_erase_of_mem drop]
        omega
      intro j hj
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      exact (f j m).imp (fun z => mem_erase.mpr ⟨ne,z⟩) id
    have := card_pos.mpr ⟨x,hx⟩
    refine Or.inr ⟨by omega,c.erase x,?_,retain ⟨a,ha,f⟩ le,retain g le⟩
    rw [card_erase_of_mem hx]
    omega
  rintro (⟨pos,c,hc,⟨a,ha,f⟩,g⟩|⟨pos,c,hc,f,g⟩)
  · refine ⟨c,hc,⟨insert i a,(card_insert_le ..).trans (by omega),?_⟩,g⟩
    intro j hj
    by_cases eq : j = i
    · exact Or.inl (mem_insert.mpr (Or.inl eq))
    exact (f j (mem_erase.mpr ⟨eq,hj⟩)).imp (mem_insert_of_mem ·) id
  exact ⟨insert (r i) c,(card_insert_le ..).trans (by omega),
    extend f (fun j hj => least j (mem_union_left _ hj)),
    extend g (fun j hj => least j (mem_union_right _ hj))⟩

omit [DecidableEq I] in
theorem smaller (hi : i ∈ s) (valid : l i ≤ r i) :
    (later l s (r i)).card + (later l u (r i)).card < s.card + u.card := by
  have red : (later l s (r i)).card < s.card := by
    apply card_lt_card
    exact ⟨filter_subset ..,fun inc => (not_lt.mpr valid) (mem_filter.mp (inc hi)).2⟩
  exact Nat.add_lt_add_of_lt_of_le red (card_le_card (filter_subset ..))

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared
