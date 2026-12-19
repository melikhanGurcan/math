import IntervalCertificates.Rays

/-! At each extreme knot the primal from its adjacent ray gains one
active measurement inequality. The normalized optimal multipliers form
a segment with two five-row endpoints and six-row strict mixtures. -/
namespace IntervalCertificates
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

namespace LeftExtreme

/-- The parameters are the weights on rows 11 and 13. -/
def pair (a b : ℝ) : Fin 26 → ℝ :=
  ![0,a+b,0,0,0,0,a+b,0,2*a+b,0,0,a,0,b,0,0,0,0,a+2*b,0,0,0,0,0,0,0]

def attains (u : Fin 26 → ℝ) : Prop :=
  matchingDual (realRows sharedRows) (sharedRhs (-45)) (castVec sharedW) (10) u

private theorem tight (u : Fin 26 → ℝ) (d : attains u) :
    ∀ i : Fin 26, i ∉ ({1,6,8,11,13,18} : Finset (Fin 26)) → u i = 0 := by
  have hf := LeftRay.feasible (-45) le_rfl
  rw [show (-(-45)-35 : ℝ) = 10 by norm_num] at hf
  intro i hi
  apply Room.strictRowZero d hf
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,LeftRay.primal,rayRhsVector,
      dot,Fin.sum_univ_succ])

private def mask (a b c d e f : ℝ) : Fin 26 → ℝ :=
  ![0,a,0,0,0,0,b,0,c,0,0,d,0,e,0,0,0,0,f,0,0,0,0,0,0,0]

private theorem balance (a b c d e f : ℝ)
    (hc : Cancels (realRows sharedRows) (mask a b c d e f)) :
    mask a b c d e f = pair d e := by
  have h₀ := hc.2 ⟨0,by decide⟩
  have h₃ := hc.2 ⟨3,by decide⟩
  have h₄ := hc.2 ⟨4,by decide⟩
  have h₅ := hc.2 ⟨5,by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h₀ h₃ h₄ h₅
  funext i
  fin_cases i <;> norm_num [mask,pair] <;> linarith only [h₀,h₃,h₄,h₅]

private theorem param (u : Fin 26 → ℝ) (d : attains u) :
    u = pair (u 11) (u 13) := by
  have hz := tight u d
  have H : u = mask (u 1) (u 6) (u 8) (u 11) (u 13) (u 18) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  rw [H] at hc
  exact H.trans (balance _ _ _ _ _ _ hc)

private theorem weight (a b : ℝ) : dot (pair a b) (castVec sharedW) = a + 7*b := by
  norm_num [dot,Fin.sum_univ_succ,pair,castVec,sharedW]
  ring

theorem dual (u : Fin 26 → ℝ) :
    attains u ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + 7*b = 1 ∧ u = pair a b := by
  constructor
  · intro d
    have h := param u d
    have hw := d.2.1
    rw [h,weight] at hw
    exact ⟨u 11,u 13,d.1.1 _,d.1.1 _,hw,h⟩
  · rintro ⟨a,b,ha,hb,hn,rfl⟩
    refine ⟨⟨?_,?_⟩,(weight a b).trans hn,?_⟩
    · intro i
      fin_cases i <;> norm_num [pair] <;> linarith
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ,pair,realRows,castVec,sharedRows] <;> ring
    · norm_num [dot,Fin.sum_univ_succ,pair,rayRhsVector]
      linarith only [hn]

theorem common : pair 1 0 = LeftRay.multiplier := by
  funext i
  fin_cases i <;> norm_num [pair,LeftRay.multiplier]

theorem alternative : rowMass (pair 0 (1/7)) = 5 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair 0 (1/7) i ≠ 0) =
      ({1,6,8,13,18} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [pair] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem interior (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rowMass (pair a b) = 6 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair a b i ≠ 0) =
      ({1,6,8,11,13,18} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> simp +decide [pair] <;> linarith
  unfold rowMass
  rw [hs]
  decide

theorem classification (u : Fin 26 → ℝ) (d : attains u) :
    (u = LeftRay.multiplier ∧ rowMass u = 5) ∨
    (u = pair 0 (1/7) ∧ rowMass u = 5) ∨ rowMass u = 6 := by
  obtain ⟨a,b,ha,hb,hn,rfl⟩ := (dual u).mp d
  rcases hb.eq_or_lt with e|p
  · have hh : a = 1 := by linarith
    rw [hh, ← e,common]
    exact Or.inl ⟨rfl,LeftRay.mass⟩
  rcases ha.eq_or_lt with f|q
  · have hh : b = 1/7 := by linarith
    rw [hh, ← f]
    exact Or.inr (Or.inl ⟨rfl,alternative⟩)
  exact Or.inr (Or.inr (interior a b q p))

theorem exhibits :
    attains LeftRay.multiplier ∧ attains (pair 0 (1/7)) ∧
    LeftRay.multiplier ≠ pair 0 (1/7) ∧ ∃ u, attains u ∧ rowMass u = 6 := by
  refine ⟨(dual _).mpr ⟨1,0,by norm_num,le_rfl,by norm_num,common.symm⟩,
    (dual _).mpr ⟨0,1/7,le_rfl,by norm_num,by norm_num,rfl⟩,?_,
    pair (1/2) (1/14), (dual _).mpr ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩,
    interior _ _ (by norm_num) (by norm_num)⟩
  intro h
  have h' := congrFun h 13
  change (0 : ℝ) = 1/7 at h'
  norm_num at h'

theorem shortest (u : Fin 26 → ℝ) :
    attains u ∧ rowMass u = 5 ↔ u = LeftRay.multiplier ∨ u = pair 0 (1/7) := by
  constructor
  · rintro ⟨d,m⟩
    rcases classification u d with h|h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · rw [h] at m
      contradiction
  · rintro (rfl|rfl)
    · exact ⟨exhibits.1,LeftRay.mass⟩
    · exact ⟨exhibits.2.1,alternative⟩

end LeftExtreme

namespace RightExtreme

/-- The parameters are the weights on rows 10 and 12. -/
def pair (a b : ℝ) : Fin 26 → ℝ :=
  ![a+b,0,0,0,0,0,0,a+b,0,2*a+b,a,0,b,0,0,0,0,0,0,a+2*b,0,0,0,0,0,0]

def attains (u : Fin 26 → ℝ) : Prop :=
  matchingDual (realRows sharedRows) (sharedRhs (263/5)) (castVec sharedW) (58/5) u

private theorem tight (u : Fin 26 → ℝ) (d : attains u) :
    ∀ i : Fin 26, i ∉ ({0,7,9,10,12,19} : Finset (Fin 26)) → u i = 0 := by
  have hf := RightRay.feasible (263/5) le_rfl
  rw [show (263/5-41 : ℝ) = 58/5 by norm_num] at hf
  intro i hi
  apply Room.strictRowZero d hf
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,RightRay.primal,rayRhsVector,
      dot,Fin.sum_univ_succ])

private def mask (a b c d e f : ℝ) : Fin 26 → ℝ :=
  ![a,0,0,0,0,0,0,b,0,c,d,0,e,0,0,0,0,0,0,f,0,0,0,0,0,0]

private theorem balance (a b c d e f : ℝ)
    (hc : Cancels (realRows sharedRows) (mask a b c d e f)) :
    mask a b c d e f = pair d e := by
  have h₀ := hc.2 ⟨0,by decide⟩
  have h₃ := hc.2 ⟨3,by decide⟩
  have h₄ := hc.2 ⟨4,by decide⟩
  have h₅ := hc.2 ⟨5,by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h₀ h₃ h₄ h₅
  funext i
  fin_cases i <;> norm_num [mask,pair] <;> linarith only [h₀,h₃,h₄,h₅]

private theorem param (u : Fin 26 → ℝ) (d : attains u) :
    u = pair (u 10) (u 12) := by
  have hz := tight u d
  have H : u = mask (u 0) (u 7) (u 9) (u 10) (u 12) (u 19) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  rw [H] at hc
  exact H.trans (balance _ _ _ _ _ _ hc)

private theorem weight (a b : ℝ) : dot (pair a b) (castVec sharedW) = a + 7*b := by
  norm_num [dot,Fin.sum_univ_succ,pair,castVec,sharedW]
  ring

theorem dual (u : Fin 26 → ℝ) :
    attains u ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + 7*b = 1 ∧ u = pair a b := by
  constructor
  · intro d
    have h := param u d
    have hw := d.2.1
    rw [h,weight] at hw
    exact ⟨u 10,u 12,d.1.1 _,d.1.1 _,hw,h⟩
  · rintro ⟨a,b,ha,hb,hn,rfl⟩
    refine ⟨⟨?_,?_⟩,(weight a b).trans hn,?_⟩
    · intro i
      fin_cases i <;> norm_num [pair] <;> linarith
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ,pair,realRows,castVec,sharedRows] <;> ring
    · norm_num [dot,Fin.sum_univ_succ,pair,rayRhsVector]
      linarith only [hn]

theorem common : pair 1 0 = RightRay.multiplier := by
  funext i
  fin_cases i <;> norm_num [pair,RightRay.multiplier]

theorem alternative : rowMass (pair 0 (1/7)) = 5 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair 0 (1/7) i ≠ 0) =
      ({0,7,9,12,19} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [pair] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem interior (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rowMass (pair a b) = 6 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair a b i ≠ 0) =
      ({0,7,9,10,12,19} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> simp +decide [pair] <;> linarith
  unfold rowMass
  rw [hs]
  decide

theorem classification (u : Fin 26 → ℝ) (d : attains u) :
    (u = RightRay.multiplier ∧ rowMass u = 5) ∨
    (u = pair 0 (1/7) ∧ rowMass u = 5) ∨ rowMass u = 6 := by
  obtain ⟨a,b,ha,hb,hn,rfl⟩ := (dual u).mp d
  rcases hb.eq_or_lt with e|p
  · have hh : a = 1 := by linarith
    rw [hh, ← e,common]
    exact Or.inl ⟨rfl,RightRay.mass⟩
  rcases ha.eq_or_lt with f|q
  · have hh : b = 1/7 := by linarith
    rw [hh, ← f]
    exact Or.inr (Or.inl ⟨rfl,alternative⟩)
  exact Or.inr (Or.inr (interior a b q p))

theorem exhibits :
    attains RightRay.multiplier ∧ attains (pair 0 (1/7)) ∧
    RightRay.multiplier ≠ pair 0 (1/7) ∧ ∃ u, attains u ∧ rowMass u = 6 := by
  refine ⟨(dual _).mpr ⟨1,0,by norm_num,le_rfl,by norm_num,common.symm⟩,
    (dual _).mpr ⟨0,1/7,le_rfl,by norm_num,by norm_num,rfl⟩,?_,
    pair (1/2) (1/14), (dual _).mpr ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩,
    interior _ _ (by norm_num) (by norm_num)⟩
  intro h
  have h' := congrFun h 12
  change (0 : ℝ) = 1/7 at h'
  norm_num at h'

theorem shortest (u : Fin 26 → ℝ) :
    attains u ∧ rowMass u = 5 ↔ u = RightRay.multiplier ∨ u = pair 0 (1/7) := by
  constructor
  · rintro ⟨d,m⟩
    rcases classification u d with h|h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · rw [h] at m
      contradiction
  · rintro (rfl|rfl)
    · exact ⟨exhibits.1,RightRay.mass⟩
    · exact ⟨exhibits.2.1,alternative⟩

end RightExtreme

namespace Axis

theorem uniqueKnot0 :
    ¬(∃! u, matchingDual (realRows sharedRows) (sharedRhs (-45)) (castVec sharedW) 10 u ∧
      rowMass u = 5) := by
  intro h
  obtain ⟨h₁, h₂, hne, _⟩ := LeftExtreme.exhibits
  exact hne (h.unique ⟨h₁, LeftRay.mass⟩ ⟨h₂, LeftExtreme.alternative⟩)

theorem uniqueKnot12 :
    ¬(∃! u, matchingDual (realRows sharedRows) (sharedRhs (263/5)) (castVec sharedW) (58/5) u ∧
      rowMass u = 5) := by
  intro h
  obtain ⟨h₁, h₂, hne, _⟩ := RightExtreme.exhibits
  exact hne (h.unique ⟨h₁, RightRay.mass⟩ ⟨h₂, RightExtreme.alternative⟩)

theorem uniqueRayLeft (t : ℝ) (h : t < -45) :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (-t-35) u ∧
      rowMass u = 5 := by
  refine ⟨LeftRay.multiplier, ⟨LeftRay.dual t, LeftRay.mass⟩, ?_⟩
  exact fun u hu => LeftRay.unique t h u hu.1

theorem uniqueRayRight (t : ℝ) (h : 263/5 < t) :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t-41) u ∧
      rowMass u = 5 := by
  refine ⟨RightRay.multiplier, ⟨RightRay.dual t, RightRay.mass⟩, ?_⟩
  exact fun u hu => RightRay.unique t h u hu.1

end Axis
end
end IntervalCertificates
#print axioms IntervalCertificates.LeftExtreme.dual
#print axioms IntervalCertificates.LeftExtreme.classification
#print axioms IntervalCertificates.LeftExtreme.exhibits
#print axioms IntervalCertificates.LeftExtreme.shortest
#print axioms IntervalCertificates.RightExtreme.dual
#print axioms IntervalCertificates.RightExtreme.classification
#print axioms IntervalCertificates.RightExtreme.exhibits
#print axioms IntervalCertificates.RightExtreme.shortest
#print axioms IntervalCertificates.Axis.uniqueKnot0
#print axioms IntervalCertificates.Axis.uniqueKnot12
#print axioms IntervalCertificates.Axis.uniqueRayLeft
#print axioms IntervalCertificates.Axis.uniqueRayRight
