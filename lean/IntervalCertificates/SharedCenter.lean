import IntervalCertificates.HiddenFinite

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared
open Finset
noncomputable section
variable {I : Type}

/-- At most h centres can be used across both indexed records.
    The two allowances for uncovered indices are separate. -/
def Joint (t : I → ℝ) (ε : ℝ) (s u : Finset I) (d e h : ℕ) :=
  ∃ (a b : Finset I) (c : Finset ℝ), a.card ≤ d ∧ b.card ≤ e ∧ c.card ≤ h ∧
    (∀ i ∈ s, i ∈ a ∨ ∃ x ∈ c, |t i - x| ≤ ε) ∧
     ∀ i ∈ u, i ∈ b ∨ ∃ x ∈ c, |t i - x| ≤ ε

variable {t : I → ℝ} {ε : ℝ} {s u : Finset I} {d e h z : ℕ}

theorem individual (w : Joint t ε s u d e h) :
    cost t ε s h ≤ d ∧ cost t ε u h ≤ e := by
  obtain ⟨a,b,c,ha,hb,hc,f,g⟩ := w
  exact ⟨bound ⟨a,c,ha,hc,f⟩,bound ⟨b,c,hb,hc,g⟩⟩

variable [DecidableEq I]

theorem combine (w : Joint t ε s u d e h) :
    cost t ε (s ∪ u) h ≤ d + e := by
  obtain ⟨a,b,c,ha,hb,hc,f,g⟩ := w
  refine bound ⟨a ∪ b,c,(card_union_le ..).trans (Nat.add_le_add ha hb),hc,?_⟩
  intro i hi
  rcases mem_union.mp hi with r|r
  · exact (f i r).imp (mem_union_left _) id
  · exact (g i r).imp (mem_union_right _) id

/-- A common deletion budget is equivalent to a split chosen together
    with the centres. Each receiver uses its own fresh path indices. -/
theorem split (sep : Disjoint s u) :
    Can t ε (s ∪ u) z h ↔ ∃ d e, d + e ≤ z ∧ Joint t ε s u d e h := by
  constructor
  · rintro ⟨b,c,hb,hc,w⟩
    have dis : Disjoint (b ∩ s) (b ∩ u) :=
      sep.mono (inter_subset_right ..) (inter_subset_right ..)
    refine ⟨_,_,?_,b ∩ s,b ∩ u,c,le_rfl,le_rfl,hc,?_,?_⟩
    · rw [← card_union_of_disjoint dis]
      exact (card_le_card (union_subset (inter_subset_left ..) (inter_subset_left ..))).trans hb
    · intro i hi
      exact (w i (mem_union_left _ hi)).imp (fun h => mem_inter.mpr ⟨h,hi⟩) id
    · intro i hi
      exact (w i (mem_union_right _ hi)).imp (fun h => mem_inter.mpr ⟨h,hi⟩) id
  rintro ⟨d,e,le,w⟩
  exact costIff.mpr ((combine w).trans le)

theorem sumLe (t : I → ℝ) (ε : ℝ) (sep : Disjoint s u) (h : ℕ) :
    cost t ε s h + cost t ε u h ≤ cost t ε (s ∪ u) h := by
  obtain ⟨d,e,le,w⟩ := (split sep).mp (attained t ε (s ∪ u) h)
  exact (Nat.add_le_add (individual w).1 (individual w).2).trans le

/-- The separate optima are compatible exactly when the pooled
    minimum equals their sum. -/
theorem simultaneous (sep : Disjoint s u) :
    Joint t ε s u (cost t ε s h) (cost t ε u h) h ↔
    cost t ε (s ∪ u) h = cost t ε s h + cost t ε u h := by
  refine ⟨fun w => le_antisymm (combine w) (sumLe t ε sep h),fun eq => ?_⟩
  obtain ⟨d,e,le,w⟩ := (split sep).mp (attained t ε (s ∪ u) h)
  obtain ⟨a,b⟩ := individual w
  rwa [show cost t ε s h = d by omega, show cost t ε u h = e by omega]

/-- No centre variables occur in this test. The right side only needs
    a finite maximum for each subset. It applies at the separate minima. -/
theorem criterion (pos : 0 ≤ ε) (sep : Disjoint s u) :
    Joint t ε s u (cost t ε s h) (cost t ε u h) h ↔
    ∀ p ⊆ s ∪ u, p.card ≤ cost t ε s h + cost t ε u h + h * finiteLoad t ε p := by
  rw [simultaneous sep,← finiteIff pos,costIff]
  exact ⟨fun e => e.le,fun le => le_antisymm le (sumLe t ε sep h)⟩

def gap (t : I → ℝ) (ε : ℝ) (s u : Finset I) (h : ℕ) :=
  cost t ε (s ∪ u) h - (cost t ε s h + cost t ε u h)

def hits (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :=
  s.card - cost t ε s h

/-- Any positive or zero coupling loss lies below an integer multiple
    of h. The complementary amount of coverage bounds that same multiple. -/
theorem spacing (pos : 0 ≤ ε) (sep : Disjoint s u) (t : I → ℝ) (h : ℕ) :
    ∃ k, gap t ε s u h ≤ h*k ∧ gap t ε s u h ≤ hits t ε s h ∧
    gap t ε s u h ≤ hits t ε u h ∧
    gap t ε s u h + h*k ≤ hits t ε s h + hits t ε u h := by
  obtain ⟨p,sub,_,eq,_⟩ := adjacent pos t (s ∪ u) h
  have piece (a : Finset I) :
      (p ∩ a).card ≤ cost t ε a h + h * load t ε p := by
    apply weakBound (inter_subset_right ..) _ (attained t ε a h)
    intro x
    refine le_trans (card_le_card ?_) (atMost t ε p x)
    intro i hi
    obtain ⟨hi,ok⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_inter.mp hi).1,ok⟩
  have both : p.card ≤ (p ∩ s).card + (p ∩ u).card := by
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro i hi
    rcases mem_union.mp (sub hi) with w|w
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,w⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,w⟩)
  have a := piece s
  have b := piece u
  have c : (p ∩ s).card ≤ s.card := card_le_card (inter_subset_right ..)
  have d : (p ∩ u).card ≤ u.card := card_le_card (inter_subset_right ..)
  have e := sumLe t ε sep h
  refine ⟨load t ε p,?_⟩
  unfold gap hits
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared
