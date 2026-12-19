import IntervalCertificates.Complete
import IntervalCertificates.Slice

/- Exact support sizes of the normalized dual optima at the two endpoints.
   The coordinates a and b are the weights on two exclusive rows. -/
namespace IntervalCertificates.Room.Endpoints
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000


namespace Left

def shift : E := together (-168/17)
def pair (a b : ℝ) : Fin 26 → ℝ :=
  ![a+4*b,0,0,0,b,0,0,a+5*b,0,0,0,0,2*a+6*b,0,0,a,0,0,0,3*a+10*b,a,0,0,b,0,0]

private theorem tight (u : Fin 26 → ℝ) (d : attains shift u) :
    ∀ i : Fin 26, i ∉ ({0,4,7,12,15,19,20,23} : Finset (Fin 26)) → u i = 0 := by
  have hf : Feasible (realRows sharedRows) (rhs shift) (castVec sharedW) (val shift)
      (moved (-168/17)) := by
    refine ⟨by norm_num [shift,val,together],?_⟩
    intro i
    fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,val,together,shift]
  intro i hi
  apply strictRowZero d hf
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,val,together,shift])

private def mask (x0 x4 x7 x12 x15 x19 x20 x23 : ℝ) : Fin 26 → ℝ :=
  ![x0,0,0,0,x4,0,0,x7,0,0,0,0,x12,0,0,x15,0,0,0,x19,x20,0,0,x23,0,0]

private theorem aux (x0 x4 x7 x12 x15 x19 x20 x23 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x0 x4 x7 x12 x15 x19 x20 x23)) :
    mask x0 x4 x7 x12 x15 x19 x20 x23 = pair x15 x4 := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> norm_num [mask,pair] <;> linarith only [h0,h1,h2,h3,h4,h5]

private theorem param (u : Fin 26 → ℝ) (d : attains shift u) :
    u = pair (u 15) (u 4) := by
  have hz := tight u d
  have H : u = mask (u 0) (u 4) (u 7) (u 12) (u 15) (u 19) (u 20) (u 23) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  rw [H] at hc
  exact H.trans (aux _ _ _ _ _ _ _ _ hc)

private theorem weight (a b : ℝ) :
    dot (pair a b) (castVec sharedW) = 17*a + 43*b := by
  norm_num [dot,Fin.sum_univ_succ,pair,castVec,sharedW]
  ring

theorem dual (u : Fin 26 → ℝ) :
    attains shift u ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 17*a + 43*b = 1 ∧ u = pair a b := by
  constructor
  · intro d
    have h := param u d
    have hw := d.2.1
    rw [h,weight] at hw
    exact ⟨u 15,u 4,d.1.1 _,d.1.1 _,hw,h⟩
  · rintro ⟨a,b,ha,hb,hn,rfl⟩
    refine ⟨⟨?_,?_⟩,(weight a b).trans hn,?_⟩
    · intro i
      fin_cases i <;> norm_num [pair] <;> linarith
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ,pair,realRows,castVec,sharedRows] <;> ring
    · norm_num [dot,Fin.sum_univ_succ,pair,rhs,val,shift,together]
      linarith

theorem common : pair (1/17) 0 = combo (1/17) 0 := by
  funext i
  fin_cases i <;> norm_num [pair,combo,place]

theorem alternative : rowMass (pair 0 (1/43)) = 6 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair 0 (1/43) i ≠ 0) =
      ({0,4,7,12,19,23} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [pair] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem interior (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rowMass (pair a b) = 8 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair a b i ≠ 0) =
      ({0,4,7,12,15,19,20,23} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> simp +decide [pair] <;> linarith
  unfold rowMass
  rw [hs]
  decide

theorem classification (u : Fin 26 → ℝ) (d : attains shift u) :
    (u = combo (1/17) 0 ∧ rowMass u = 6) ∨
    (u = pair 0 (1/43) ∧ rowMass u = 6) ∨ rowMass u = 8 := by
  obtain ⟨a,b,ha,hb,hn,rfl⟩ := (dual u).mp d
  rcases hb.eq_or_lt with e|p
  · have hh : a = 1/17 := by linarith
    rw [hh, ← e,common]
    exact Or.inl ⟨rfl,massSix⟩
  rcases ha.eq_or_lt with f|q
  · have hh : b = 1/43 := by linarith
    rw [hh, ← f]
    exact Or.inr (Or.inl ⟨rfl,alternative⟩)
  exact Or.inr (Or.inr (interior a b q p))

theorem minimum (u : Fin 26 → ℝ) (d : attains shift u) : 6 ≤ rowMass u := by
  rcases classification u d with h|h|h
  · exact h.2.ge
  · rw [h.2]
  · rw [h]; decide

theorem exhibits :
    attains shift (combo (1/17) 0) ∧ attains shift (pair 0 (1/43)) ∧
    combo (1/17) 0 ≠ pair 0 (1/43) ∧
    ∃ u, attains shift u ∧ rowMass u = 8 := by
  refine ⟨(dual _).mpr ⟨1/17,0,by norm_num,le_rfl,by norm_num,common.symm⟩,
    (dual _).mpr ⟨0,1/43,le_rfl,by norm_num,by norm_num,rfl⟩,?_,
    pair (1/34) (1/86), (dual _).mpr ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩,
    interior _ _ (by norm_num) (by norm_num)⟩
  intro h
  have h' := congrFun h 4
  change (0 : ℝ) = 1/43 at h'
  norm_num at h'

theorem shortest (u : Fin 26 → ℝ) :
    attains shift u ∧ rowMass u = 6 ↔ u = combo (1/17) 0 ∨ u = pair 0 (1/43) := by
  constructor
  · rintro ⟨d,m⟩
    rcases classification u d with h|h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · rw [h] at m
      contradiction
  · rintro (rfl | rfl)
    · exact ⟨exhibits.1,massSix⟩
    · exact ⟨exhibits.2.1,alternative⟩

end Left


namespace Right

def shift : E := together (540/17)
def pair (a b : ℝ) : Fin 26 → ℝ :=
  ![a+b,0,0,0,0,b,0,a,0,0,0,0,2*a+b,0,0,a+2*b,b,0,0,3*a+2*b,a+2*b,0,0,0,0,0]

private theorem tight (u : Fin 26 → ℝ) (d : attains shift u) :
    ∀ i : Fin 26, i ∉ ({0,5,7,12,15,16,19,20} : Finset (Fin 26)) → u i = 0 := by
  have hf : Feasible (realRows sharedRows) (rhs shift) (castVec sharedW) (val shift)
      (moved (540/17)) := by
    refine ⟨by norm_num [shift,val,together],?_⟩
    intro i
    fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,val,together,shift]
  intro i hi
  apply strictRowZero d hf
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,val,together,shift])

private def mask (x0 x5 x7 x12 x15 x16 x19 x20 : ℝ) : Fin 26 → ℝ :=
  ![x0,0,0,0,0,x5,0,x7,0,0,0,0,x12,0,0,x15,x16,0,0,x19,x20,0,0,0,0,0]

private theorem aux (x0 x5 x7 x12 x15 x16 x19 x20 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x0 x5 x7 x12 x15 x16 x19 x20)) :
    mask x0 x5 x7 x12 x15 x16 x19 x20 = pair x7 x5 := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> norm_num [mask,pair] <;> linarith only [h0,h1,h2,h3,h4,h5]

private theorem param (u : Fin 26 → ℝ) (d : attains shift u) :
    u = pair (u 7) (u 5) := by
  have hz := tight u d
  have H : u = mask (u 0) (u 5) (u 7) (u 12) (u 15) (u 16) (u 19) (u 20) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := d.1
  rw [H] at hc
  exact H.trans (aux _ _ _ _ _ _ _ _ hc)

private theorem weight (a b : ℝ) :
    dot (pair a b) (castVec sharedW) = 17*a + 18*b := by
  norm_num [dot,Fin.sum_univ_succ,pair,castVec,sharedW]
  ring

theorem dual (u : Fin 26 → ℝ) :
    attains shift u ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 17*a + 18*b = 1 ∧ u = pair a b := by
  constructor
  · intro d
    have h := param u d
    have hw := d.2.1
    rw [h,weight] at hw
    exact ⟨u 7,u 5,d.1.1 _,d.1.1 _,hw,h⟩
  · rintro ⟨a,b,ha,hb,hn,rfl⟩
    refine ⟨⟨?_,?_⟩,(weight a b).trans hn,?_⟩
    · intro i
      fin_cases i <;> norm_num [pair] <;> linarith
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ,pair,realRows,castVec,sharedRows] <;> ring
    · norm_num [dot,Fin.sum_univ_succ,pair,rhs,val,shift,together]
      linarith

theorem common : pair (1/17) 0 = combo (1/17) 0 := by
  funext i
  fin_cases i <;> norm_num [pair,combo,place]

theorem alternative : rowMass (pair 0 (1/18)) = 7 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair 0 (1/18) i ≠ 0) =
      ({0,5,12,15,16,19,20} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> norm_num [pair] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem interior (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rowMass (pair a b) = 8 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => pair a b i ≠ 0) =
      ({0,5,7,12,15,16,19,20} : Finset (Fin 26)) := by
    ext i
    fin_cases i <;> simp +decide [pair] <;> linarith
  unfold rowMass
  rw [hs]
  decide

theorem classification (u : Fin 26 → ℝ) (d : attains shift u) :
    (u = combo (1/17) 0 ∧ rowMass u = 6) ∨
    (u = pair 0 (1/18) ∧ rowMass u = 7) ∨ rowMass u = 8 := by
  obtain ⟨a,b,ha,hb,hn,rfl⟩ := (dual u).mp d
  rcases hb.eq_or_lt with e|p
  · have hh : a = 1/17 := by linarith
    rw [hh, ← e,common]
    exact Or.inl ⟨rfl,massSix⟩
  rcases ha.eq_or_lt with f|q
  · have hh : b = 1/18 := by linarith
    rw [hh, ← f]
    exact Or.inr (Or.inl ⟨rfl,alternative⟩)
  exact Or.inr (Or.inr (interior a b q p))

theorem minimum (u : Fin 26 → ℝ) (d : attains shift u) : 6 ≤ rowMass u := by
  rcases classification u d with h|h|h
  · exact h.2.ge
  · rw [h.2]; decide
  · rw [h]; decide

theorem exhibits :
    attains shift (combo (1/17) 0) ∧ attains shift (pair 0 (1/18)) ∧
    combo (1/17) 0 ≠ pair 0 (1/18) ∧
    ∃ u, attains shift u ∧ rowMass u = 8 := by
  refine ⟨(dual _).mpr ⟨1/17,0,by norm_num,le_rfl,by norm_num,common.symm⟩,
    (dual _).mpr ⟨0,1/18,le_rfl,by norm_num,by norm_num,rfl⟩,?_,
    pair (1/34) (1/36), (dual _).mpr ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩,
    interior _ _ (by norm_num) (by norm_num)⟩
  intro h
  have h' := congrFun h 5
  change (0 : ℝ) = 1/18 at h'
  norm_num at h'

theorem shortest (u : Fin 26 → ℝ) :
    attains shift u ∧ rowMass u = 6 ↔ u = combo (1/17) 0 := by
  constructor
  · rintro ⟨d,m⟩
    rcases classification u d with h|h|h
    · exact h.1
    · rw [h.2] at m
      contradiction
    · rw [h] at m
      contradiction
  · rintro rfl
    exact ⟨exhibits.1,massSix⟩

end Right


end
end IntervalCertificates.Room.Endpoints
open IntervalCertificates.Room.Endpoints
#print axioms Left.dual
#print axioms Left.classification
#print axioms Left.minimum
#print axioms Left.exhibits
#print axioms Left.shortest
#print axioms Right.dual
#print axioms Right.classification
#print axioms Right.minimum
#print axioms Right.exhibits
#print axioms Right.shortest
