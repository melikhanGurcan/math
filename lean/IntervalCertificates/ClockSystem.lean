import IntervalCertificates.ClockExtrema

/- Expand row 23 of the delay system at the level of primal inequalities,
column balances and the normalization. The compressed multiplier u 23
is a bookkeeping variable equal to the sum of the first-edge weights.
It does not contribute a row to the expanded system. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

def start : Fin 6 → ℝ := ![0,0,1,0,2,2]
def stop : Fin 6 → ℝ := ![0,0,0,1,0,0]

theorem endpoints (j : Fin 6) :
    realRows sharedRows 23 j = start j - stop j := by
  unfold realRows
  rw [show sharedRows 23 = ![0,0,1,-1,2,2] by rfl]
  fin_cases j <;> norm_num [castVec,start,stop]

theorem rhsZero (t : ℝ) : sharedRhs t 23 = 0 := by
  norm_num +decide [sharedRhs,sharedB]

theorem weightThree : castVec sharedW 23 = (3:ℝ) := by
  change ((3:ℚ) : ℝ) = 3
  norm_num

def expanded (r d a b l h R : ℝ) (x : Fin 6 → ℝ) (w z : Fin n → ℝ) : Prop :=
  0 ≤ R ∧ inside (leftEdge r d a l) (rightEdge r d b h) x ∧
  (∀ i : Fin 26, i ≠ 23 → dot (realRows sharedRows i) x ≤
    sharedRhs (10*r-5) i + R * castVec sharedW i) ∧
  ∀ i, dot start x - z i ≤ R * w i ∧ z i - dot stop x ≤ R * (3-w i)

theorem expandedIff (hn : 0 < n) (R : ℝ) (x : Fin 6 → ℝ) (w : Fin n → ℝ) :
    (∃ z, expanded r d a b l h R x w z) ↔ shifted r d a b l h R x := by
  have row : dot (realRows sharedRows 23) x = dot start x - dot stop x := by
    simp only [dot,endpoints,sub_mul,sum_sub_distrib]
  have proj := projection hn (dot start x) (dot stop x) (R*3) (fun i => R * w i)
  constructor
  · rintro ⟨z,g,p,u,f⟩
    refine ⟨⟨g,fun i => ?_⟩,p⟩
    by_cases e : i = 23
    · rw [e,row,rhsZero,weightThree,zero_add]
      exact proj.mp ⟨z,fun j => ⟨(f j).1,by rw [← mul_sub]; exact (f j).2⟩⟩
    exact u _ e
  · rintro ⟨⟨g,u⟩,p⟩
    have e := u 23
    rw [row,rhsZero,weightThree,zero_add] at e
    obtain ⟨z,f⟩ := proj.mpr e
    exact ⟨z,g,p,fun i _ => u i,fun j => ⟨(f j).1,by rw [mul_sub]; exact (f j).2⟩⟩

def kept (f : Fin 26 → ℝ) : ℝ := ∑ i ∈ univ.erase 23, f i

theorem splitRow (f : Fin 26 → ℝ) : ∑ i, f i = kept f + f 23 :=
  (sum_erase_add _ f (mem_univ _)).symm

def expandedAttains (r d a b l h : ℝ) (w : Fin n → ℝ)
    (u : Fin 26 → ℝ) (p q : Fin 6 → ℝ) (x y : Fin n → ℝ) : Prop :=
  (∀ i, i ≠ 23 → 0 ≤ u i) ∧ side p ∧ side q ∧
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, -x i + y i = 0) ∧
  (∑ i, x i) = u 23 ∧
  kept (fun i => u i * castVec sharedW i) + (∑ i, (w i*x i + (3-w i)*y i)) = 1 ∧
  (∀ j, kept (fun i => u i * realRows sharedRows i j) +
    (∑ i, x i)*start j - (∑ i, y i)*stop j + p j - q j = 0) ∧
  -kept (fun i => u i * sharedRhs (10*r-5) i) -
    dot p (rightEdge r d b h) + dot q (leftEdge r d a l) = r + excess r d h

variable {u : Fin 26 → ℝ} {p q : Fin 6 → ℝ} {x y : Fin n → ℝ}

theorem massIdentity (w : Fin n → ℝ) (f : Flow (u 23) x y) :
    dot u (castVec sharedW) =
      kept (fun i => u i * castVec sharedW i) + (∑ i, (w i*x i + (3-w i)*y i)) := by
  rw [dot,splitRow,weightThree,(totals f 3 w).2,mul_comm (u 23)]

theorem columnIdentity (j : Fin 6) (f : Flow (u 23) x y) :
    columnSum u j = kept (fun i => u i * realRows sharedRows i j) +
      (∑ i, x i)*start j - (∑ i, y i)*stop j := by
  rw [columnSum,splitRow,endpoints,f.mass,← funext f.balance,f.mass,mul_sub,← add_sub_assoc]

theorem scoreIdentity :
    displacedScore r d a b l h u p q =
      -kept (fun i => u i * sharedRhs (10*r-5) i) -
        dot p (rightEdge r d b h) + dot q (leftEdge r d a l) := by
  rw [displacedScore,score,dot,splitRow,rhsZero,mul_zero,add_zero]

theorem compress (w : Fin n → ℝ) :
    expandedAttains r d a b l h w u p q x y ↔
      attains r d a b l h u p q ∧ Flow (u 23) x y := by
  constructor
  · rintro ⟨g,hp,hq,nx,_,b,m,e,j,s⟩
    have f : Flow (u 23) x y := ⟨nx,fun i => by linarith only [b i],m⟩
    refine ⟨⟨⟨?_,hp,hq,(massIdentity w f).trans e,?_⟩,scoreIdentity.trans s⟩,f⟩
    · intro i
      by_cases eq : i = 23
      · rw [eq,← m]
        exact sum_nonneg fun i _ => nx i
      exact g _ eq
    · intro i
      rw [columnIdentity i f]
      exact j i
  · rintro ⟨⟨⟨g,hp,hq,e,j⟩,s⟩,f⟩
    refine ⟨fun i _ => g i,hp,hq,f.nonneg,?_,?_,f.mass,(massIdentity w f).symm.trans e,
      ?_,scoreIdentity.symm.trans s⟩
    · intro i
      rw [← f.balance i]
      exact f.nonneg i
    · intro i
      rw [f.balance i,neg_add_cancel]
    · intro i
      rw [← columnIdentity i f]
      exact j i

end
end IntervalCertificates.Axis.DelayBox.Count.Clock
