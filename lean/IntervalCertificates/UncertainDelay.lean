import IntervalCertificates.Conditioning
import IntervalCertificates.RightCells

/-! Interval information on coordinates 0, 2 and 5 of the delay system.
The added inequalities carry zero radius weight. We distinguish their
multipliers from those on the original 26 rows. -/
namespace IntervalCertificates.Axis.DelayBox
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def held (j : Fin 6) : Prop := j = 0 ∨ j = 2 ∨ j = 5

def inside (l h x : Fin 6 → ℝ) : Prop :=
  ∀ j, held j → l j ≤ x j ∧ x j ≤ h j

def interior (l h x : Fin 6 → ℝ) : Prop :=
  ∀ j, held j → l j < x j ∧ x j < h j

def admissible (t r : ℝ) (l h x : Fin 6 → ℝ) : Prop :=
  Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) r x ∧ inside l h x

/-- The original optimum is unchanged whenever its witness remains in the box. -/
theorem optimalInBox {t r : ℝ} {l h x : Fin 6 → ℝ}
    (opt : Optimal (realRows sharedRows) (sharedRhs t) (castVec sharedW) r x)
    (hx : inside l h x) :
    admissible t r l h x ∧ ∀ s y, admissible t s l h y → r ≤ s :=
  ⟨⟨opt.1,hx⟩,fun s y hy => opt.2 s y hy.1⟩

def side (p : Fin 6 → ℝ) : Prop := (∀ j, 0 ≤ p j) ∧ ∀ j, ¬held j → p j = 0

/-- p multiplies upper bounds and q multiplies negated lower bounds. -/
def normalized (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ side p ∧ side q ∧ dot u (castVec sharedW) = 1 ∧
  ∀ j, columnSum u j + p j - q j = 0

def score (t : ℝ) (l h : Fin 6 → ℝ) (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  -dot u (sharedRhs t) - dot p h + dot q l

variable {t r : ℝ} {l h x : Fin 6 → ℝ} {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ}

/-- No feasibility assumption is needed for the algebraic decomposition. -/
theorem gapIdentity (t r : ℝ) (l h x : Fin 6 → ℝ) (hn : normalized u p q) :
    r - score t l h u p q =
    dot u (rowGap t r x) + dot p (fun j => h j - x j) + dot q (fun j => x j - l j) := by
  have col : ∑ i, u i * dot (realRows sharedRows i) x = dot q x - dot p x := by
    simp only [dot,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, ← sub_mul]
    have e : columnSum u j = q j - p j := by linarith only [hn.2.2.2.2 j]
    exact congrArg (· * x j) e
  have gap : dot u (rowGap t r x) =
      dot u (sharedRhs t) + r * dot u (castVec sharedW) -
      ∑ i, u i * dot (realRows sharedRows i) x := by
    unfold rowGap dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [gap, col, hn.2.2.2.1]
  simp only [score,dot,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem rowNonneg (hn : normalized u p q) (a : admissible t r l h x) :
    0 ≤ dot u (rowGap t r x) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hn.1 i) (sub_nonneg.mpr (a.1.2 i))

private theorem sideNonneg {d : Fin 6 → ℝ} (hp : side p) (hd : ∀ j, held j → 0 ≤ d j)
    (j : Fin 6) : 0 ≤ p j * d j := by
  by_cases hj : held j
  · exact mul_nonneg (hp.1 j) (hd j hj)
  · rw [hp.2 j hj, zero_mul]

theorem lowerBound (hn : normalized u p q) (a : admissible t r l h x) :
    score t l h u p q ≤ r := by
  apply sub_nonneg.mp
  rw [gapIdentity t r l h x hn]
  exact add_nonneg (add_nonneg (rowNonneg hn a)
    (Finset.sum_nonneg fun j _ => sideNonneg (d := fun k => h k - x k)
      hn.2.1 (fun k hk => sub_nonneg.mpr (a.2 k hk).2) j))
    (Finset.sum_nonneg fun j _ => sideNonneg (d := fun k => x k - l k)
      hn.2.2.1 (fun k hk => sub_nonneg.mpr (a.2 k hk).1) j)

private theorem sideZero {d : Fin 6 → ℝ} (hp : side p) (hd : ∀ j, held j → 0 < d j)
    (eq : dot p d = 0) : p = 0 := by
  funext j
  by_cases hj : held j
  · have nz := sideNonneg (d := d) hp (fun k hk => (hd k hk).le)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nz k)).mp eq j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz).resolve_right (hd j hj).ne'
  · exact hp.2 _ hj

/-- For strict side margins, matching the radius forces the added
    multipliers to vanish. The converse embeds every original certificate. -/
theorem strictIff (fx : Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) r x)
    (hx : interior l h x) :
    (normalized u p q ∧ score t l h u p q = r) ↔
    (reaches t r u ∧ p = 0 ∧ q = 0) := by
  constructor
  · rintro ⟨hn,eq⟩
    have ix : inside l h x := fun j hj => ⟨(hx j hj).1.le,(hx j hj).2.le⟩
    have a := rowNonneg hn (l := l) (h := h) ⟨fx,ix⟩
    have b : 0 ≤ dot p (fun j => h j - x j) :=
      Finset.sum_nonneg fun j _ => sideNonneg (d := fun k => h k - x k)
        hn.2.1 (fun k hk => sub_nonneg.mpr (ix k hk).2) j
    have c : 0 ≤ dot q (fun j => x j - l j) :=
      Finset.sum_nonneg fun j _ => sideNonneg (d := fun k => x k - l k)
        hn.2.2.1 (fun k hk => sub_nonneg.mpr (ix k hk).1) j
    have e := gapIdentity t r l h x hn
    rw [eq] at e
    have hp := sideZero (d := fun j => h j - x j) hn.2.1
      (fun j hj => sub_pos.mpr (hx j hj).2) (by linarith only [e,a,b,c])
    have hq := sideZero (d := fun j => x j - l j) hn.2.2.1
      (fun j hj => sub_pos.mpr (hx j hj).1) (by linarith only [e,a,b,c])
    refine ⟨⟨⟨hn.1,?_⟩, hn.2.2.2.1, ?_⟩,hp,hq⟩
    · intro j
      simpa [hp,hq,columnSum] using hn.2.2.2.2 j
    · simpa [score,hp,hq,dot] using eq
  · rintro ⟨hu,rfl,rfl⟩
    refine ⟨⟨hu.1.1,by simp [side],by simp [side],hu.2.1,?_⟩,?_⟩
    · intro j
      simpa [columnSum] using hu.1.2 j
    · simpa [score,dot] using hu.2.2

/-- Every attaining normalized dual in the open cell has exactly the four
    original rows 16, 19, 23 and 24. There is no side multiplier. -/
theorem strictRigidity (lo : -23/6 < t) (hi : t < 20/3)
    (fx : Feasible (realRows sharedRows) (sharedRhs t) (castVec sharedW) (t/10+1/2) x)
    (hx : interior l h x) :
    (normalized u p q ∧ score t l h u p q = t/10+1/2) ↔
    (u = onSlice 0 (1/10) (1/10) (1/10) (1/10) ∧ rowMass u = 4 ∧ p = 0 ∧ q = 0) := by
  have fix (v) (hv : reaches t (t/10+1/2) v) :
      v = onSlice 0 (1/10) (1/10) (1/10) (1/10) := by
    rw [show t/10+1/2 = (1/10)*t+1/2 by ring] at hv
    exact fixed8 t lo hi v hv
  have data : sharedAt t (t/10+1/2) 4 := by
    rw [show t/10+1/2 = (1/10)*t+1/2 by ring]
    exact cell8 t lo hi
  obtain ⟨v,hv,sz⟩ := data.2.1
  rw [strictIff fx hx]
  constructor
  · rintro ⟨hu,hp,hq⟩
    exact ⟨fix u hu, by rw [fix u hu, ← fix v hv, sz],hp,hq⟩
  · rintro ⟨hu,_,hp,hq⟩
    exact ⟨by rw [hu, ← fix v hv]; exact hv,hp,hq⟩

private theorem sliceZero (a b c d e : ℝ) (tight : ∀ i ∈ sliceRows, rowGap t r x i = 0) :
    dot (onSlice a b c d e) (rowGap t r x) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ sliceRows
  · rw [tight i hi,mul_zero]
  · have z : onSlice a b c d e i = 0 := by
      fin_cases i <;> first | rfl | exact False.elim (hi (by decide))
    rw [z,zero_mul]

/-- The projected triple A,C,E with the necessary side rows. -/
theorem normalizedACE :
    normalized (onSlice (1/7) 0 (2/7) 0 (1/7)) ![0,0,2/7,0,0,3/7] ![1/7,0,0,0,0,0] := by
  refine ⟨conditioningObstruction.1,?_,?_,conditioningObstruction.2.1,?_⟩
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held] <;> decide
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
  · intro j
    fin_cases j <;> norm_num [columnSum,onSlice,Fin.sum_univ_succ,realRows,castVec,sharedRows]

/-- The projected triple A,B,D needs no side row for coordinate 5. -/
theorem normalizedABD :
    normalized (onSlice (1/9) (1/9) 0 (2/9) 0) ![2/9,0,0,0,0,0] ![0,0,1/9,0,0,0] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [onSlice]
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
  · constructor <;> intro j <;> fin_cases j <;> norm_num [held]
    decide
  · rw [conditioningWeight]
    norm_num
  · intro j
    fin_cases j <;> norm_num [columnSum,onSlice,Fin.sum_univ_succ,realRows,castVec,sharedRows]

/-- The losses are signed. A box excluding the reference point can
    increase a dual score, giving a lower bound for a displaced problem. -/
theorem scoreACE (l h : Fin 6 → ℝ) (tight : ∀ i ∈ sliceRows, rowGap t r x i = 0) :
    score t l h (onSlice (1/7) 0 (2/7) 0 (1/7)) ![0,0,2/7,0,0,3/7] ![1/7,0,0,0,0,0] =
      r - ((x 0 - l 0) + 2*(h 2 - x 2) + 3*(h 5 - x 5))/7 := by
  have eq := gapIdentity t r l h x normalizedACE
  rw [sliceZero _ _ _ _ _ tight] at eq
  norm_num [dot,Fin.sum_univ_succ] at eq
  rw [show ((2 : Fin 3).succ.succ.succ : Fin 6) = 5 by rfl] at eq
  linarith only [eq]

theorem scoreABD (l h : Fin 6 → ℝ) (tight : ∀ i ∈ sliceRows, rowGap t r x i = 0) :
    score t l h (onSlice (1/9) (1/9) 0 (2/9) 0) ![2/9,0,0,0,0,0] ![0,0,1/9,0,0,0] =
      r - (2*(h 0 - x 0) + (x 2 - l 2))/9 := by
  have eq := gapIdentity t r l h x normalizedABD
  rw [sliceZero _ _ _ _ _ tight] at eq
  norm_num [dot,Fin.sum_univ_succ] at eq
  linarith only [eq]

end
end IntervalCertificates.Axis.DelayBox
