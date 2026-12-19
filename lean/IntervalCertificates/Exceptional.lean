import IntervalCertificates.SharedCells
import IntervalCertificates.Tight

/-!
At the exceptional knot four competing dual scores coincide. The normalized
optimal multipliers are parametrized by a weighted simplex. Each coordinate
can be read off directly from an exclusive row.
-/
namespace IntervalCertificates.Exceptional
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

def best (u : Fin 26 → ℝ) : Prop :=
  matchingDual (realRows sharedRows) (sharedRhs (64/3)) (castVec sharedW) 3 u

def face (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 13*a + 50*b + 17*c + 27*d = 1

def coeff (a b c d : ℝ) : Fin 26 → ℝ :=
  ![a+5*b+c+3*d, 0, b, 0, 0, 0, 0, a+6*b+c+3*d, 0, 0, 0, a,
    2*a+7*b+2*c+3*d, 0, 0, b+c, d, 0, 0, 3*a+12*b+3*c+6*d, c, 0, 0, d, 0, 0]

theorem coordinates (a b c d : ℝ) :
    coeff a b c d 11 = a ∧ coeff a b c d 2 = b ∧
    coeff a b c d 20 = c ∧ coeff a b c d 16 = d := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem rhsCast :
    castVec (sharedB (64/3)) = sharedRhs (64/3) := by
  simpa using sharedRhsCast (64/3)

private theorem tight (u : Fin 26 → ℝ) (h : best u) :
    ∀ i : Fin 26, i ∉ ({0,2,7,11,12,15,16,19,20,23} : Finset (Fin 26)) → u i = 0 := by
  unfold best at h
  rw [← rhsCast] at h
  have hf := (checkQ_sound shareAcceptK6).1
  norm_num only [Rat.cast_ofNat] at hf
  intro i hi
  apply Room.strictRowZero h hf
  fin_cases i <;> first | (exfalso; exact hi (by decide)) |
    (norm_num [realRows,castVec,sharedRows,sharedW,sharePointK6,sharedB,dot,Fin.sum_univ_succ])

private def mask (x y z j k l m n p q : ℝ) : Fin 26 → ℝ :=
  ![x,0,y,0,0,0,0,z,0,0,0,j,k,0,0,l,m,0,0,n,p,0,0,q,0,0]

private theorem eliminate (x y z j k l m n p q : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x y z j k l m n p q)) :
    mask x y z j k l m n p q = coeff j y p m := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [Fin.sum_univ_succ,mask,realRows,castVec,sharedRows] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> norm_num [mask,coeff] <;> linarith only [h0,h1,h2,h3,h4,h5]

private theorem recover (u : Fin 26 → ℝ) (h : best u) :
    u = coeff (u 11) (u 2) (u 20) (u 16) := by
  have hz := tight u h
  have H : u = mask (u 0) (u 2) (u 7) (u 11) (u 12) (u 15) (u 16) (u 19) (u 20) (u 23) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hc := h.1
  rw [H] at hc
  exact H.trans (eliminate _ _ _ _ _ _ _ _ _ _ hc)

private theorem weight (a b c d : ℝ) :
    dot (coeff a b c d) (castVec sharedW) = 13*a + 50*b + 17*c + 27*d := by
  norm_num [dot,Fin.sum_univ_succ,coeff,castVec,sharedW]
  ring

/-- Exact description of the entire optimal dual face. -/
theorem parametrization (u : Fin 26 → ℝ) :
    best u ↔ ∃ a b c d, face a b c d ∧ u = coeff a b c d := by
  constructor
  · intro h
    have hp := recover u h
    have hw := h.2.1
    rw [hp, weight] at hw
    exact ⟨_,_,_,_,⟨h.1.1 _,h.1.1 _,h.1.1 _,h.1.1 _,hw⟩,hp⟩
  · rintro ⟨a,b,c,d,⟨ha,hb,hc,hd,hn⟩,rfl⟩
    unfold best
    rw [← rhsCast]
    refine ⟨⟨?_,?_⟩,(weight a b c d).trans hn,?_⟩
    · intro i
      fin_cases i <;> norm_num [coeff] <;> linarith
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ,coeff,realRows,castVec,sharedRows] <;> ring
    · norm_num [dot,Fin.sum_univ_succ,coeff,castVec,sharedB]
      linarith

def used (x : ℝ) : ℕ := if x = 0 then 0 else 1

/-- The four common rows are always present. Row 15 is shared by two vertices. -/
theorem support (a b c d : ℝ) (h : face a b c d) :
    rowMass (coeff a b c d) = 4 + used a + used b + used c + used (b+c) + 2 * used d := by
  obtain ⟨ha,hb,hc,hd,hn⟩ := h
  have f0 : a+5*b+c+3*d ≠ 0 := by linarith
  have f7 : a+6*b+c+3*d ≠ 0 := by linarith
  have f12 : 2*a+7*b+2*c+3*d ≠ 0 := by linarith
  have f19 : 3*a+12*b+3*c+6*d ≠ 0 := by linarith
  unfold rowMass
  rw [Finset.card_filter]
  simp [Fin.sum_univ_succ,coeff,used,f0,f7,f12,f19]
  by_cases hd0 : d = 0 <;> simp only [hd0, if_true, if_false] <;> omega

private theorem positiveUsed (x : ℝ) (h : 0 < x) : used x = 1 := by
  exact if_neg h.ne'

theorem shortest (u : Fin 26 → ℝ) :
    best u ∧ rowMass u = 5 ↔ u = coeff (1/13) 0 0 0 := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨a,b,c,d,f,rfl⟩ := (parametrization u).mp h
    rw [support _ _ _ _ f] at m
    obtain ⟨_,hb,hc,hd,hn⟩ := f
    have hb0 : b = 0 := by
      by_contra e
      have p := lt_of_le_of_ne hb (Ne.symm e)
      rw [positiveUsed b p,positiveUsed (b+c) (by linarith)] at m
      omega
    have hc0 : c = 0 := by
      by_contra e
      have p := lt_of_le_of_ne hc (Ne.symm e)
      rw [positiveUsed c p,positiveUsed (b+c) (by linarith)] at m
      omega
    have hd0 : d = 0 := by
      by_contra e
      rw [positiveUsed d (lt_of_le_of_ne hd (Ne.symm e))] at m
      omega
    have ha : a = 1/13 := by linarith
    rw [ha,hb0,hc0,hd0]
  · rintro rfl
    have h : face (1/13) 0 0 0 := by norm_num [face]
    refine ⟨(parametrization _).mpr ⟨_,_,_,_,h,rfl⟩,?_⟩
    rw [support _ _ _ _ h]
    norm_num [used]

theorem uniqueShortest :
    ∃! u, best u ∧ rowMass u = 5 := by
  exact ⟨_,(shortest _).mpr rfl,fun u => (shortest u).mp⟩

/-- Each cardinality from five through ten occurs in the optimal face. -/
theorem spectrum (k : ℕ) :
    (∃ u, best u ∧ rowMass u = k) ↔ 5 ≤ k ∧ k ≤ 10 := by
  constructor
  · rintro ⟨u,h,rfl⟩
    refine ⟨sharedAnchorK6.2.2 u h,?_⟩
    obtain ⟨a,b,c,d,f,rfl⟩ := (parametrization u).mp h
    have one (x : ℝ) : used x ≤ 1 := by unfold used; split <;> decide
    rw [support _ _ _ _ f]
    have := one a
    have := one b
    have := one c
    have := one (b+c)
    have := one d
    omega
  · rintro ⟨lo,hi⟩
    have witness (a b c d : ℝ) (f : face a b c d) (s : ℕ)
        (e : 4 + used a + used b + used c + used (b+c) + 2 * used d = s) :
        ∃ u, best u ∧ rowMass u = s :=
      ⟨_,(parametrization _).mpr ⟨_,_,_,_,f,rfl⟩,(support _ _ _ _ f).trans e⟩
    have range : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness (1/13) 0 0 0 (by norm_num [face]) _ (by norm_num [used])
    · exact witness 0 (1/50) 0 0 (by norm_num [face]) _ (by norm_num [used])
    · exact witness (1/63) (1/63) 0 0 (by norm_num [face]) _ (by norm_num [used])
    · exact witness (1/80) (1/80) (1/80) 0 (by norm_num [face]) _ (by norm_num [used])
    · exact witness 0 (1/94) (1/94) (1/94) (by norm_num [face]) _ (by norm_num [used])
    · exact witness (1/107) (1/107) (1/107) (1/107) (by norm_num [face]) _ (by norm_num [used])

/-- The score of a fixed dual on the entire moving-centre axis. -/
theorem score (a b c d t : ℝ) (f : face a b c d) :
    matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW)
      (3 + (3*a+12*b+3*c+6*d)*(t-64/3)) (coeff a b c d) := by
  have h := (parametrization _).mpr ⟨a,b,c,d,f,rfl⟩
  refine ⟨h.1,h.2.1,?_⟩
  have e : -dot (coeff a b c d) (sharedRhs t) =
      -dot (coeff a b c d) (sharedRhs (64/3)) + (3*a+12*b+3*c+6*d)*(t-64/3) := by
    simp +decide [dot,Fin.sum_univ_succ,sharedRhs,sharedB,coeff]
    ring
  rw [e,h.2.2]

def active (t : ℝ) (u : Fin 26 → ℝ) : Prop :=
  ∃ r x, Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) r x ∧
    matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) r u

/-- Only the smallest-slope vertex can persist to the left. -/
theorem persistsLeft (t : ℝ) (ht : t < 64/3) (u : Fin 26 → ℝ)
    (h : best u) (e : active t u) : u = coeff 0 0 (1/17) 0 := by
  obtain ⟨a,b,c,d,f,rfl⟩ := (parametrization u).mp h
  obtain ⟨r,x,hx,hu⟩ := e
  have w := score 0 0 (1/17) 0 t (by norm_num [face])
  have hh := (score a b c d t f).2.2.symm.trans hu.2.2
  have bound := (w.2.2.ge.trans (lowerBound w.1 w.2.1 hx)).trans hh.ge
  have sl : 3*a+12*b+3*c+6*d ≤ 3/17 := by
    by_contra bad
    have q := lt_of_not_ge bad
    have p := mul_lt_mul_of_neg_right q (sub_neg.mpr ht)
    linarith only [p,bound]
  obtain ⟨ha,hb,hc,hd,hn⟩ := f
  have za : a = 0 := by linarith
  have zb : b = 0 := by linarith
  have zc : c = 1/17 := by linarith
  have zd : d = 0 := by linarith
  rw [za,zb,zc,zd]

/-- Only the largest-slope vertex can persist to the right. -/
theorem persistsRight (t : ℝ) (ht : 64/3 < t) (u : Fin 26 → ℝ)
    (h : best u) (e : active t u) : u = coeff 0 (1/50) 0 0 := by
  obtain ⟨a,b,c,d,f,rfl⟩ := (parametrization u).mp h
  obtain ⟨r,x,hx,hu⟩ := e
  have w := score 0 (1/50) 0 0 t (by norm_num [face])
  have hh := (score a b c d t f).2.2.symm.trans hu.2.2
  have bound := (w.2.2.ge.trans (lowerBound w.1 w.2.1 hx)).trans hh.ge
  have sl : 6/25 ≤ 3*a+12*b+3*c+6*d := by
    by_contra bad
    have q := lt_of_not_ge bad
    have p := mul_lt_mul_of_pos_right q (sub_pos.mpr ht)
    linarith only [p,bound]
  obtain ⟨ha,hb,hc,hd,hn⟩ := f
  have za : a = 0 := by linarith
  have zb : b = 1/50 := by linarith
  have zc : c = 0 := by linarith
  have zd : d = 0 := by linarith
  rw [za,zb,zc,zd]

/-- Every other multiplier on the optimal face is active at this point alone. -/
theorem pointOnly (u : Fin 26 → ℝ) (h : best u)
    (l : u ≠ coeff 0 0 (1/17) 0) (r : u ≠ coeff 0 (1/50) 0 0) (t : ℝ) :
    active t u ↔ t = 64/3 := by
  constructor
  · intro e
    rcases lt_trichotomy t (64/3) with ht|ht|ht
    · exact False.elim (l (persistsLeft t ht u h e))
    · exact ht
    · exact False.elim (r (persistsRight t ht u h e))
  · rintro rfl
    obtain ⟨x,hx⟩ := sharedAnchorK6.1
    exact ⟨3,x,hx.1,h⟩

theorem shortestPointOnly (t : ℝ) :
    active t (coeff (1/13) 0 0 0) ↔ t = 64/3 := by
  apply pointOnly _ ((shortest _).mpr rfl).1
  · intro e
    have p := congrFun e 11
    change (1 : ℝ)/13 = 0 at p
    norm_num at p
  · intro e
    have p := congrFun e 11
    change (1 : ℝ)/13 = 0 at p
    norm_num at p

end
end IntervalCertificates.Exceptional
#print axioms IntervalCertificates.Exceptional.parametrization
#print axioms IntervalCertificates.Exceptional.support
#print axioms IntervalCertificates.Exceptional.spectrum
#print axioms IntervalCertificates.Exceptional.uniqueShortest
#print axioms IntervalCertificates.Exceptional.pointOnly
#print axioms IntervalCertificates.Exceptional.shortestPointOnly
