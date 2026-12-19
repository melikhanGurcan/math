import IntervalCertificates.ShiftMinimum

/-! The full attaining face and the list of all shortest normalized
    multipliers, counting both model and interval rows. -/
namespace IntervalCertificates.Axis.DelayBox
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ} {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

/-- All optimizers, without a sparsity assumption. -/
theorem attainingIff (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10)
    (hn : normalized u p q) :
    displacedScore r d a b l h u p q = r + excess r d h ↔
      (∀ i : Fin 26, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0) ∧
      (u 17 = 0 ∨ q 5 = 0) ∧
      u 23 * (excess r d h - d/3) = 0 ∧
      (u 18-u 17) * (excess r d h - (3*d-3*h-2*r)/7) = 0 ∧
      u 17 * (excess r d h - (3*d-8*r)/7) = 0 ∧
      u 0 * (center r 0 + 10 - d) = 0 ∧ q 0*a = 0 ∧ p 2*b = 0 ∧ q 5*(h+l) = 0 := by
  constructor
  · intro he
    obtain ⟨hz,hs⟩ := shiftedFace lo hi hd ha hb hl hh lim hn he
    exact ⟨hz,hs,(coneOptimalIff ha hb hl hh lim hn hz hs).mp he⟩
  · rintro ⟨hz,hs,w⟩
    exact (coneOptimalIff ha hb hl hh lim hn hz hs).mpr w

private theorem maskSize {k : ℕ} {x : Fin k → ℝ} {S : Finset (Fin k)}
    (hs : ∀ i ∈ S, 0 < x i) :
    S.card ≤ rowMass x ∧ (rowMass x ≤ S.card → ∀ i ∉ S, x i = 0) := by
  let T := Finset.univ.filter (fun i => x i ≠ 0)
  have sub : S ⊆ T := fun i hi => mem_filter.mpr ⟨mem_univ _,(hs i hi).ne'⟩
  refine ⟨card_le_card sub,fun h i hi => ?_⟩
  have e : S = T := eq_of_subset_of_card_le sub h
  by_contra hn
  apply hi
  rw [e]
  exact mem_filter.mpr ⟨mem_univ _,hn⟩

private theorem forceZeros (U : Finset (Fin 26)) (P Q : Finset (Fin 6))
    (hu : ∀ i ∈ U, 0 < u i) (hp : ∀ i ∈ P, 0 < p i) (hq : ∀ i ∈ Q, 0 < q i)
    (le : rowMass u + rowMass p + rowMass q ≤ U.card + P.card + Q.card) :
    (∀ i ∉ U, u i = 0) ∧ (∀ i ∉ P, p i = 0) ∧ (∀ i ∉ Q, q i = 0) := by
  obtain ⟨a₀,a₁⟩ := maskSize hu
  obtain ⟨b₀,b₁⟩ := maskSize hp
  obtain ⟨c₀,c₁⟩ := maskSize hq
  exact ⟨a₁ (by omega),b₁ (by omega),c₁ (by omega)⟩

private theorem identify {k : ℕ} {x y : Fin k → ℝ} {S : Finset (Fin k)}
    (hz : ∀ i ∉ S, x i = 0) (eq : ∀ i ∈ S, x i = y i)
    (hz' : ∀ i ∉ S, y i = 0) : x = y := by
  funext i
  by_cases hi : i ∈ S
  · exact eq i hi
  · rw [hz i hi,hz' i hi]

def initialVector (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  u = onSlice (1/9) (1/9) 0 (2/9) 0 ∧ p = ![2/9,0,0,0,0,0] ∧ q = ![0,0,1/9,0,0,0]

def cappedVector (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  u = cappedRows ∧ p = ![3/7,0,0,0,0,3/7] ∧ q = 0

def finalVector (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  u = finalRows ∧ p = ![2/7,0,0,0,0,0] ∧ q = ![0,0,1/7,0,0,0]

private theorem initialOnly (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (h6 : 0 < u 6) (h24 : 0 < u 24) (h23 : 0 < u 23)
    (hp : 0 < p 0) (hq : 0 < q 2)
    (le : rowMass u + rowMass p + rowMass q ≤ 5) : initialVector u p q := by
  obtain ⟨x,y,z⟩ := forceZeros (u:=u) (p:=p) (q:=q) {6,23,24} {0} {2}
    (by intro i hi; simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> assumption)
    (by simpa using hp) (by simpa using hq)
    (by rw [show ({6,23,24} : Finset (Fin 26)).card = 3 by decide,card_singleton,card_singleton]
        exact le)
  obtain ⟨m,a₁,a₂,a₃,a₄,_⟩ := coneComponents hn hz
  have ze := x 0 (by decide)
  have zs := x 17 (by decide)
  have zt := x 18 (by decide)
  have nq := z 0 (by decide)
  have np := y 2 (by decide)
  refine ⟨identify x ?_ ?_,identify y ?_ ?_,identify z ?_ ?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · change u 6 = 1/9
      linarith
    · change u 23 = 1/9
      linarith
    · change u 24 = 2/9
      linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    change p 0 = 2/9
    linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    change q 2 = 1/9
    linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim

private theorem cappedOnly (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (h6 : 0 < u 6) (h24 : 0 < u 24) (h18 : 0 < u 18)
    (hp : 0 < p 0) (hq : 0 < p 5)
    (le : rowMass u + rowMass p + rowMass q ≤ 5) : cappedVector u p q := by
  obtain ⟨x,y,z⟩ := forceZeros (u:=u) (p:=p) (q:=q) {6,18,24} {0,5} ∅
    (by intro i hi; simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> assumption)
    (by intro i hi; simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl <;> assumption)
    (by simp)
    (by rw [show ({6,18,24} : Finset (Fin 26)).card = 3 by decide,
            show ({0,5} : Finset (Fin 6)).card = 2 by decide,card_empty]
        exact le)
  obtain ⟨m,a₁,a₂,a₃,_,a₅⟩ := coneComponents hn hz
  have ze := x 0 (by decide)
  have zs := x 17 (by decide)
  have zt := x 23 (by decide)
  have nq := z 0 (by decide)
  have np := z 5 (by decide)
  refine ⟨identify x ?_ ?_,identify y ?_ ?_,funext (fun j => z j (by simp))⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · change u 6 = 3/7
      linarith
    · change u 18 = 1/7
      linarith
    · change u 24 = 2/7
      linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · change p 0 = 3/7
      linarith
    · change p 5 = 3/7
      linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim

private theorem finalOnly (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (h6 : 0 < u 6) (h24 : 0 < u 24) (h17 : u 17 = 1/7) (h18 : 0 < u 18)
    (hp : 0 < p 0) (hq : 0 < q 2)
    (le : rowMass u + rowMass p + rowMass q ≤ 6) : finalVector u p q := by
  have j : 0 < u 17 := by linarith
  obtain ⟨x,y,z⟩ := forceZeros (u:=u) (p:=p) (q:=q) {6,17,18,24} {0} {2}
    (by intro i hi; simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> assumption)
    (by simpa using hp) (by simpa using hq)
    (by rw [show ({6,17,18,24} : Finset (Fin 26)).card = 4 by decide,
            card_singleton,card_singleton]
        exact le)
  obtain ⟨m,a₁,a₂,a₃,a₄,_⟩ := coneComponents hn hz
  have ze := x 0 (by decide)
  have zt := x 23 (by decide)
  have nq := z 0 (by decide)
  have np := y 2 (by decide)
  refine ⟨identify x ?_ ?_,identify y ?_ ?_,identify z ?_ ?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · change u 6 = 1/7
      linarith
    · exact h17
    · change u 18 = 1/7
      linarith
    · change u 24 = 1/7
      linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    change p 0 = 2/7
    linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    change q 2 = 1/7
    linarith
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim

/-- A shortest vector counts every nonzero model and side multiplier. -/
def shortestTotal (r d a b l h : ℝ) (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  normalized u p q ∧ displacedScore r d a b l h u p q = r + excess r d h ∧
  ∀ v s t, normalized v s t → displacedScore r d a b l h v s t = r + excess r d h →
    rowMass u + rowMass p + rowMass q ≤ rowMass v + rowMass s + rowMass t

private theorem nonfinalCases (hn : normalized u p q)
    (hz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 17 → i ≠ 18 → i ≠ 23 → i ≠ 24 → u i = 0)
    (hs : u 17 = 0 ∨ q 5 = 0)
    (le : rowMass u + rowMass p + rowMass q ≤ 5) :
    initialVector u p q ∨ cappedVector u p q := by
  obtain ⟨m,a₁,a₂,a₃,a₄,a₅⟩ := coneComponents hn hz
  have g : u 17 ≤ u 18 := by
    rcases hs with hs|hs
    · linarith only [hs,hn.1 18]
    · linarith only [a₅,hs,hn.2.1.1 5]
  have g0 := hn.1 0
  have g1 := hn.1 17
  have g2 := hn.1 23
  have g3 := hn.2.2.1.1 0
  have g4 := hn.2.1.1 2
  have g5 := hn.2.2.1.1 5
  have h6 : 0 < u 6 := by linarith
  have h24 : 0 < u 24 := by linarith
  have p0 : 0 < p 0 := by linarith
  by_cases e : 0 < u 23
  · exact .inl (initialOnly hn hz h6 h24 e p0 (by linarith) le)
  by_cases f : 0 < p 5
  · exact .inr (cappedOnly hn hz h6 h24 (by linarith) p0 f le)
  have k := finalOnly hn hz h6 h24 (by linarith) (by linarith) p0 (by linarith)
    (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := k
  rw [lastSizes.2] at le
  omega

/-- This describes actual vectors, with the model and both side vectors
    fixed. In particular there are two shortest vectors exactly when
    the first two pieces tie for the maximum, including a triple tie. -/
theorem shortestIff (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10) :
    shortestTotal r d a b l h u p q ↔
      (excess r d h = d/3 ∧ initialVector u p q) ∨
      (excess r d h = (3*d-3*h-2*r)/7 ∧ cappedVector u p q) ∨
      (max (d/3) ((3*d-3*h-2*r)/7) < (3*d-8*r)/7 ∧ finalVector u p q) := by
  have near := minimumThree lo hi hd ha hb hl hh lim
  have far := minimumFour lo hi hd ha hb hl hh lim
  have e : (3*d-8*r)/7 ≤ excess r d h := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · rintro ⟨hn,he,small⟩
    obtain ⟨hz,hs⟩ := shiftedFace lo hi hd ha hb hl hh lim hn he
    rcases le_or_gt ((3*d-8*r)/7) (max (d/3) ((3*d-3*h-2*r)/7)) with win|win
    · obtain ⟨v,s,t,nv,ev,_,sv⟩ := (near win).2.1
      rcases nonfinalCases hn hz hs ((small v s t nv ev).trans sv.le) with first|second
      · refine .inl ⟨?_,first⟩
        obtain ⟨rfl,rfl,rfl⟩ := first
        rw [scoreInitial] at he
        exact (add_left_cancel he).symm
      · refine .inr (.inl ⟨?_,second⟩)
        obtain ⟨rfl,rfl,rfl⟩ := second
        rw [scoreCapped] at he
        exact (add_left_cancel he).symm
    · obtain ⟨v,s,t,nv,ev,_,sv⟩ := (far win).2.1
      obtain ⟨α,β,γ,aa,bb,cc,_,_,h18,h17,h6,h24,hp,hq,_,force⟩ :=
        coneDecomposition ha hb hl hh lim hn hz hs he
      have f := force (lt_of_le_of_lt (le_max_left _ _) win) (lt_of_le_of_lt (le_max_right _ _) win)
      refine .inr (.inr ⟨win,finalOnly hn hz ?_ ?_ ?_ ?_ ?_ ?_ ((small v s t nv ev).trans sv.le)⟩)
      all_goals linarith only [aa,bb,f,h18,h17,h6,h24,hp,hq]
  · rintro (⟨win,rfl,rfl,rfl⟩|⟨win,rfl,rfl,rfl⟩|⟨win,rfl,rfl,rfl⟩)
    · refine ⟨normalizedABD,by rw [scoreInitial,win],?_⟩
      intro v s t nv ev
      rw [firstSizes.2]
      have w := (e.trans_eq win).trans (le_max_left (d/3) ((3*d-3*h-2*r)/7))
      exact ((near w).2.2 v s t nv ev).2
    · refine ⟨normalizedCapped,by rw [scoreCapped,win],?_⟩
      intro v s t nv ev
      rw [cappedSizes.2]
      have w := (e.trans_eq win).trans (le_max_right (d/3) ((3*d-3*h-2*r)/7))
      exact ((near w).2.2 v s t nv ev).2
    · refine ⟨normalizedFinal,by rw [scoreFinal,excess,← max_assoc,max_eq_right win.le],?_⟩
      intro v s t nv ev
      rw [lastSizes.2]
      exact ((far win).2.2 v s t nv ev).2

/-- A shortest total certificate always attains the minimum number of
    model rows as well, even if some side intervals collapse. -/
theorem simultaneousMinimum (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10)
    (st : shortestTotal r d a b l h u p q) (v : Fin 26 → ℝ) (s t : Fin 6 → ℝ)
    (nv : normalized v s t) (ev : displacedScore r d a b l h v s t = r + excess r d h) :
    rowMass u ≤ rowMass v := by
  have near := minimumThree lo hi hd ha hb hl hh lim
  have e : (3*d-8*r)/7 ≤ excess r d h := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases (shortestIff lo hi hd ha hb hl hh lim).mp st with
    ⟨win,rfl,rfl,rfl⟩|⟨win,rfl,rfl,rfl⟩|⟨win,rfl,rfl,rfl⟩
  · rw [firstSizes.1]
    exact ((near ((e.trans_eq win).trans (le_max_left _ _))).2.2 v s t nv ev).1
  · rw [cappedSizes.1]
    exact ((near ((e.trans_eq win).trans (le_max_right _ _))).2.2 v s t nv ev).1
  · rw [lastSizes.1]
    exact ((minimumFour lo hi hd ha hb hl hh lim win).2.2 v s t nv ev).1

/-- The exact locus where the shortest total certificate is not unique.
    At every such parameter the list consists of the first two vectors. -/
theorem multipleShortestIff (lo : 7/60 ≤ r) (hi : r ≤ 7/6) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h) (lim : d ≤ center r 0 + 10) :
    (∃ u p q v s t, shortestTotal r d a b l h u p q ∧ shortestTotal r d a b l h v s t ∧
      ¬ (u = v ∧ p = s ∧ q = t)) ↔ 2*d = 9*h+6*r ∧ h ≤ 2*r := by
  constructor
  · rintro ⟨u,p,q,v,s,t,f,g,ne⟩
    have e : (3*d-8*r)/7 ≤ excess r d h := le_trans (le_max_right _ _) (le_max_right _ _)
    have a₀ := le_max_left (d/3) ((3*d-3*h-2*r)/7)
    have b₀ := le_max_right (d/3) ((3*d-3*h-2*r)/7)
    rcases (shortestIff lo hi hd ha hb hl hh lim).mp f with
      ⟨i,w⟩|⟨i,w⟩|⟨i,w⟩ <;>
      rcases (shortestIff lo hi hd ha hb hl hh lim).mp g with
        ⟨j,z⟩|⟨j,z⟩|⟨j,z⟩
    · exact (ne ⟨w.1.trans z.1.symm,w.2.1.trans z.2.1.symm,w.2.2.trans z.2.2.symm⟩).elim
    · constructor <;> linarith only [e,i,j]
    · linarith only [e,i,j,a₀]
    · constructor <;> linarith only [e,i,j]
    · exact (ne ⟨w.1.trans z.1.symm,w.2.1.trans z.2.1.symm,w.2.2.trans z.2.2.symm⟩).elim
    · linarith only [e,i,j,b₀]
    · linarith only [e,i,j,a₀]
    · linarith only [e,i,j,b₀]
    · exact (ne ⟨w.1.trans z.1.symm,w.2.1.trans z.2.1.symm,w.2.2.trans z.2.2.symm⟩).elim
  · rintro ⟨s,t⟩
    have m : d/3 = (3*d-3*h-2*r)/7 := by linarith
    have n : (3*d-8*r)/7 ≤ d/3 := by linarith
    have e : excess r d h = d/3 := by
      rw [excess, ← m, max_eq_left n, max_self]
    refine ⟨onSlice (1/9) (1/9) 0 (2/9) 0,![2/9,0,0,0,0,0],![0,0,1/9,0,0,0],
      cappedRows,![3/7,0,0,0,0,3/7],0,(shortestIff lo hi hd ha hb hl hh lim).mpr
      (.inl ⟨e, rfl,rfl,rfl⟩), (shortestIff lo hi hd ha hb hl hh lim).mpr
      (.inr (.inl ⟨e.trans m,rfl,rfl,rfl⟩)),?_⟩
    intro same
    have z : (1:ℝ)/9 = 0 := congrFun same.1 23
    norm_num at z

end
end IntervalCertificates.Axis.DelayBox
