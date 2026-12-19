import IntervalCertificates.PeakData

/- The combinatorial part of the six-window calculation. Each label
   from 1 to 5 has exactly two possible sites. -/
namespace IntervalCertificates.Acoustic.Peak
noncomputable section

def Leaves (S : Finset Site) :=
  (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 4 ∈ S) ∧ (1 ∈ S ∨ 5 ∈ S) ∧
  (2 ∈ S ∨ 6 ∈ S) ∧ (2 ∈ S ∨ 7 ∈ S)

variable {S : Finset Site}

theorem incident (h : Full S direct echo) : Leaves S := by
  have pair (j : Label) (x y : Site)
      (p : ∀ i, (direct i = j ∨ echo i = j) → i = x ∨ i = y) : x ∈ S ∨ y ∈ S := by
    obtain ⟨i,hi,e⟩ := h j
    rcases p i e with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  exact ⟨pair 1 0 3 (by decide), pair 2 1 4 (by decide), pair 3 1 5 (by decide),
    pair 4 2 6 (by decide), pair 5 2 7 (by decide)⟩

/-- Incompatible hits must not be selected together. -/
def Separated (S : Finset Site) :=
  (0 ∈ S → 3 ∉ S ∧ 4 ∉ S ∧ 5 ∉ S ∧ 6 ∉ S ∧ 7 ∉ S) ∧
  (1 ∈ S → 5 ∉ S) ∧ (2 ∈ S → 7 ∉ S)

theorem cardinality (S : Finset Site) :
    S.card = (if 0 ∈ S then 1 else 0) + ((if 1 ∈ S then 1 else 0) +
      ((if 2 ∈ S then 1 else 0) + ((if 3 ∈ S then 1 else 0) +
      ((if 4 ∈ S then 1 else 0) + ((if 5 ∈ S then 1 else 0) +
      ((if 6 ∈ S then 1 else 0) + (if 7 ∈ S then 1 else 0))))))) := by
  have h : S = Finset.univ.filter (fun i => i ∈ S) := by ext; simp
  conv => lhs; rw [h, Finset.card_filter]
  simp only [Site, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  try rfl

theorem possibilities (h : Leaves S) (p : Separated S) :
    S.card = 3 ∨ S.card = 5 ∨ S.card = 4 ∧ 3 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨f,g,k⟩ := p
  rw [cardinality]
  by_cases h0 : 0 ∈ S
  · obtain ⟨x,y,z,r,s⟩ := f h0
    simp [h0,x,y,z,r,s,b.resolve_right y,d.resolve_right r]
  have h3 := a.resolve_left h0
  by_cases h1 : 1 ∈ S
  · by_cases h2 : 2 ∈ S
    · simp [h0,h1,h2,h3,g h1,k h2]
      split_ifs <;> omega
    · simp [h0,h1,h2,h3,g h1,d.resolve_left h2,e.resolve_left h2]
      split_ifs <;> omega
  · by_cases h2 : 2 ∈ S
    · simp [h0,h1,h2,h3,b.resolve_left h1,c.resolve_left h1,k h2]
      split_ifs <;> omega
    · simp [h0,h1,h2,h3,b.resolve_left h1,c.resolve_left h1,d.resolve_left h2,e.resolve_left h2]

end
end IntervalCertificates.Acoustic.Peak
