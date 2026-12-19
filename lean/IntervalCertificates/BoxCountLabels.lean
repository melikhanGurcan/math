import IntervalCertificates.BoxCountFace

/-! Read the seven positivity choices from the actual labelled support.
If the last pair is present, the last affine piece cannot be active.
This resolves the only ambiguous reading of the middle mixture weight. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

abbrev Labels := Finset (Fin 26) × Finset (Fin 6) × Finset (Fin 6)
abbrev Choice := Finset (Fin 3) × Finset (Fin 4)

def support (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Labels :=
  (univ.filter (fun i => 0 < u i),univ.filter (fun i => 0 < p i),
    univ.filter (fun i => 0 < q i))

def positive (v : Point) : Choice :=
  (univ.filter (fun i => 0 < ![v.x,v.y,v.z] i),
   univ.filter (fun i => 0 < ![v.f,v.g,v.j,v.k] i))

/-- The first set chooses the positive basic pieces in order A, B, C.
The second set selects cancellations on model row 0, lower side 0,
upper side 2 and lower side 5, in this order. -/
def labels (s : Choice) : Labels :=
  (univ.filter (fun i => i = 6 ∨ i = 24 ∨ i = 0 ∧ 0 ∈ s.2 ∨
      i = 17 ∧ 2 ∈ s.1 ∨ i = 18 ∧ (1 ∈ s.1 ∨ 2 ∈ s.1) ∨ i = 23 ∧ 0 ∈ s.1),
   univ.filter (fun i => i = 0 ∨ i = 2 ∧ 2 ∈ s.2 ∨ i = 5 ∧ (3 ∈ s.2 ∨ 1 ∈ s.1)),
   univ.filter (fun i => i = 0 ∧ 1 ∈ s.2 ∨ i = 2 ∧ (2 ∈ s.2 ∨ 0 ∈ s.1 ∨ 2 ∈ s.1) ∨
      i = 5 ∧ 3 ∈ s.2))

/-- All positive entries, retaining the original labels in each group. -/
theorem readSupport {v : Point} (m : Mixture v) :
    support (model v) (upper v) (lower v) = labels (positive v) := by
  obtain ⟨x,y,z,f,g,j,k,mass⟩ := m
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num +decide [support,model,labels,positive]
    all_goals first | rfl | linarith | skip
    change 0 < v.y + v.z ↔ 0 < v.y ∨ 0 < v.z
    constructor
    · intro e
      by_contra! bad
      linarith
    · rintro (e|e) <;> linarith
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num +decide [support,upper,labels,positive]
    all_goals first | rfl | linarith | skip
    change 0 < v.k + 3*v.y ↔ 0 < v.k ∨ 0 < v.y
    constructor
    · intro e
      by_contra! bad
      linarith
    · rintro (e|e) <;> linarith
  · ext i
    fin_cases i <;> norm_num +decide [support,lower,labels,positive]
    all_goals first | rfl | skip
    change 0 < v.j + v.x + v.z ↔ 0 < v.j ∨ 0 < v.x ∨ 0 < v.z
    constructor
    · intro e
      by_contra! bad
      linarith
    · rintro (e|e|e) <;> linarith

def decode (L : Labels) : Choice :=
  (univ.filter (fun i => ![23 ∈ L.1,
      (5 ∈ L.2.2 ∧ 18 ∈ L.1) ∨ (5 ∉ L.2.2 ∧ 5 ∈ L.2.1),17 ∈ L.1] i),
   univ.filter (fun i => ![0 ∈ L.1,0 ∈ L.2.2,2 ∈ L.2.1,5 ∈ L.2.2] i))

theorem decodeLabels (s : Choice) (sep : 3 ∈ s.2 → 2 ∉ s.1) :
    decode (labels s) = s := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num +decide [decode,labels]
    all_goals first | rfl | skip
    by_cases h : 3 ∈ s.2
    · simp [h,sep h]
    · simp [h]
  · ext i
    fin_cases i <;> norm_num +decide [decode,labels] <;> rfl

end
end IntervalCertificates.Axis.DelayBox.Count
