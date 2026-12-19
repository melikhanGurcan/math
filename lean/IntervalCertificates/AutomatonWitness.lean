import IntervalCertificates.AutomatonCells

/- Construct all the listed edges using integer witnesses. One unit of
   the extra row is 1/12. Outgoing entries are stored in units of 1/48. -/
namespace IntervalCertificates.Pentagons.Automaton
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private def twice (k : Fin 7) : ℤ := ![-4,-2,-1,0,1,2,4] k
private def aIn (p : Fin 6) : ℤ := ![0,1,2,1,1,0] p
private def bIn (p : Fin 6) : ℤ := ![0,0,1,1,2,1] p

private def sample (k : Fin 7) (p : Fin 6) (b : Bool) (q : Fin 6) : ℤ :=
  if b then ![
    ![![0,0,0,0,0,0],![0,0,0,0,1,12],![0,0,0,0,1,12],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]],
    ![![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0]],
    ![![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,25,24],![0,0,0,0,25,24]],
    ![![0,0,0,1,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![0,0,0,0,1,0],![0,0,0,0,13,12],![0,0,0,0,13,12]],
    ![![0,0,1,0,0,0],![0,0,1,0,0,0],![0,0,49,48,1,0],![0,0,49,48,1,0],![0,0,97,96,9,8],![0,0,49,48,9,8]],
    ![![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,25,24,1,0],![0,0,25,24,1,0],![0,0,49,48,7,6],![0,0,25,24,7,6]],
    ![![0,0,0,0,0,0],![0,12,1,0,0,0],![0,60,13,12,1,0],![0,48,13,12,1,0],![0,84,25,24,5,4],![0,36,13,12,5,4]]] k p q
  else 0

private def aOut (k : Fin 7) (p : Fin 6) (r : ℤ) : ℤ :=
  24 * (aIn p - bIn p) + (2 + twice k) * r
private def bOut (k : Fin 7) (p : Fin 6) (r : ℤ) : ℤ :=
  24 * (aIn p + 3 * bIn p) + (2 - twice k) * r

private def stateZ (a b : ℤ) : Fin 6 :=
  if 0 < a then
    if 0 < b then
      if b < a then 2 else if a < b then 4 else 3
    else 1
  else if 0 < b then 5 else 0

private def valid (k : Fin 7) (p : Fin 6) (b : Bool) (q : Fin 6) : Bool :=
  let r := sample k p b q
  let c := aOut k p r
  let d := bOut k p r
  decide (0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ r ∧ (b = true ↔ 0 < r) ∧ stateZ c d = q)

private theorem samples :
    ∀ (k : Fin 7) (p : Fin 6) (b : Bool) (q : Fin 6),
    stepB k p b q = true → valid k p b q = true := by
  decide

private theorem stateZEq (c d : ℤ) :
    classify (c/48) (d/48) = stateZ c d := by
  simp [classify,stateZ,div_lt_div_iff_of_pos_right (show (0:ℝ) < 48 by norm_num),
    lt_div_iff₀ (show (0:ℝ) < 48 by norm_num)]

private theorem sampleLink (k : Fin 7) (p : Fin 6) (r : ℤ) :
    LinkAt (slope k) (left p) (right p) (aOut k p r / 48) (bOut k p r / 48) (r / 12) := by
  have a : (aIn p : ℝ) = left p := by fin_cases p <;> norm_num [aIn,left]
  have b : (bIn p : ℝ) = right p := by fin_cases p <;> norm_num [bIn,right]
  have t : (twice k : ℝ) = 2 * slope k := by fin_cases k <;> norm_num [twice,slope]
  unfold LinkAt aOut bOut
  push_cast
  rw [a,b,t]
  constructor <;> ring

theorem tableToStep {k : Fin 7} {p q : Fin 6} {b : Bool} (h : stepB k p b q = true) :
    step k p b q := by
  have hh := samples k p b q h
  simp only [valid, decide_eq_true_eq] at hh
  let r := sample k p b q
  refine ⟨_,_,_,?_,?_,?_,?_,(stateZEq _ _).trans hh.2.2.2.2,sampleLink k p r⟩
  · exact div_nonneg (by exact_mod_cast hh.1) (by norm_num)
  · exact div_nonneg (by exact_mod_cast hh.2.1) (by norm_num)
  · exact div_nonneg (by exact_mod_cast hh.2.2.1) (by norm_num)
  · simpa [lt_div_iff₀ (show (0:ℝ) < 12 by norm_num)] using hh.2.2.2.1

end IntervalCertificates.Pentagons.Automaton
