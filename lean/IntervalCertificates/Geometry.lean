import IntervalCertificates.Linear
import IntervalCertificates.Tight

/- The entire set of normalized optimal multipliers. The domain is specified
   by primal feasibility and strict inequalities on the other 19 rows. -/
namespace IntervalCertificates.Room
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def region (e : E) : Prop :=
  ∃ x : Fin 6 → ℝ, Feasible (realRows sharedRows) (rhs e) (castVec sharedW) (val e) x ∧
    ∀ i : Fin 26, i ∉ ({0,7,12,15,19,20,24} : Finset (Fin 26)) →
      dot (realRows sharedRows i) x < rhs e i + val e * castVec sharedW i

def attains (e : E) (u : Fin 26 → ℝ) : Prop :=
  matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) u

theorem fromBand (e : E) (h : band e) : region e :=
  ⟨point e, (pointOptimal e h).1, strictOutside e h⟩

theorem regionValue (e : E) (h : region e) :
    (∃ x, Optimal (realRows sharedRows) (rhs e) (castVec sharedW) (val e) x) ∧
    0 ≤ slack e := by
  obtain ⟨x,hx,_⟩ := h
  have ht := comboDual e (1/17) 0 (by norm_num) le_rfl (by norm_num) (zero_mul _)
  refine ⟨⟨x, acceptSound (l:=combo (1/17) 0) ⟨hx, Or.inr ht⟩⟩,?_⟩
  have eq : dot (combo 0 (1/34)) (castVec sharedW) = 1 := by
    rw [comboWeight]; norm_num
  have d := lowerBound (comboCancels 0 (1/34) le_rfl (by norm_num)) eq hx
  rw [comboScore] at d
  linarith

theorem allMultipliers (e : E) (h : region e) (u : Fin 26 → ℝ) :
    attains e u ↔ ∃ a g : ℝ, 0 ≤ a ∧ 0 ≤ g ∧ 17*a + 34*g = 1 ∧
      g*slack e = 0 ∧ u = combo a g := by
  constructor
  · intro du
    obtain ⟨x,hx,strict⟩ := h
    exact (sevenDual e u (fun i hi => strictRowZero du hx i (strict i hi))).mp du
  · rintro ⟨a,g,ha,hg,hn,hz,rfl⟩
    exact comboDual e a g ha hg hn hz

theorem uniqueIff (e : E) (h : region e) :
    (∃! u, attains e u) ↔ 0 < slack e := by
  constructor
  · rintro ⟨x,_,hu⟩
    apply lt_of_le_of_ne (regionValue e h).2
    intro hz
    obtain ⟨a,b,ne⟩ := twoOnFace e hz.symm
    exact ne ((hu _ a).trans (hu _ b).symm)
  · intro hp
    refine ⟨combo (1/17) 0, comboDual _ _ _ (by norm_num) le_rfl (by norm_num) (zero_mul _),?_⟩
    intro u du
    obtain ⟨a,g,_,_,hn,hz,hu⟩ := (allMultipliers e h u).mp du
    have hg := (mul_eq_zero.mp hz).resolve_right hp.ne'
    have ha : a = 1/17 := by linarith
    rw [hu,ha,hg]

def segment (t : ℝ) : Fin 26 → ℝ := combo ((1-t)/17) (t/34)

theorem boundaryIff (e : E) (h : region e) (hz : slack e = 0) (u : Fin 26 → ℝ) :
    attains e u ↔ ∃! t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = segment t := by
  constructor
  · intro d
    obtain ⟨a,g,ha,hg,hn,_,hu⟩ := (allMultipliers e h u).mp d
    have h1 : a = (1-34*g)/17 := by linarith
    have h2 : g = 34*g/34 := by ring
    refine ⟨34*g, ⟨by linarith,by linarith,hu.trans (congrArg₂ combo h1 h2)⟩,?_⟩
    rintro s ⟨_,_,heq⟩
    have hs : g = s/34 := (comboInj _ _ _ _ (hu.symm.trans heq)).2
    linarith
  · rintro ⟨t,⟨ha,hg,rfl⟩,_⟩
    exact comboDual e _ _ (by linarith) (by linarith) (by ring) (by rw [hz,mul_zero])

def together (t : ℝ) := vec 0 0 t 0 0 t 0
theorem shiftedInterior (t : ℝ) (lo : -154/17 < t) (hi : t < 526/17) :
    region (together t) ∧ (∃! u, attains (together t) u) := by
  have h : region (together t) := by
    refine ⟨point (together t), ⟨?_,?_⟩,?_⟩
    · norm_num [val,together]
    · intro i
      fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,point,rhs,dot,
        Fin.sum_univ_succ,X,Y,U,V,val,together] <;> linarith
    · intro i h
      fin_cases i <;> first | (exfalso; exact h (by decide)) |
        (norm_num [realRows,castVec,sharedRows,sharedW,point,rhs,dot,
          Fin.sum_univ_succ,X,Y,U,V,val,together] <;> linarith)
  exact ⟨h,(uniqueIff _ h).mpr (by norm_num [slack,together])⟩

theorem properExtension : ∃ e, region e ∧ ¬ band e := by
  refine ⟨together 1,(shiftedInterior 1 (by norm_num) (by norm_num)).1,?_⟩
  intro h
  have ht := h.2.2.1
  norm_num [together] at ht
end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.regionValue
#print axioms IntervalCertificates.Room.allMultipliers
#print axioms IntervalCertificates.Room.uniqueIff
#print axioms IntervalCertificates.Room.boundaryIff
#print axioms IntervalCertificates.Room.shiftedInterior
#print axioms IntervalCertificates.Room.properExtension
