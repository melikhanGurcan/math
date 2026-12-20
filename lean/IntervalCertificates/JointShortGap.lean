import IntervalCertificates.JointShortTransfer

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000
/- The gap word realizes its two targets for both starts. -/

def gap (p : ℕ) : Counts := fun c => 1 ≤ c ∧ c ≠ 2 ∧ c ≤ p

def missing (n p : ℕ) :=
  decide (n < 2^18 ∧ p < 18) && atAll 18 fun c =>
    n.testBit c == decide (1 ≤ c ∧ c ≠ 2 ∧ c ≤ p)

def showsGap (w : Recipe) (k : ℕ) :=
  missing (normal (value w)) (3*k-3) && missing (FiniteMasks.minimal (value w)) k

variable {p n k e : ℕ} {w : Recipe}

theorem gap_ok (h : missing n p = true) (c : ℕ) : gap p c ↔ n.testBit c = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨low,lt⟩ := of_decide_eq_true a
  by_cases y : c < 18
  · rw [eq_of_beq (all_ok _ _ b c y),decide_eq_true_eq]
    rfl
  have above := low.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 18 ≤ c))
  rw [Nat.testBit_lt_two_pow above]
  unfold gap
  simp [show ¬ c ≤ p by omega]

theorem bigger (h : e = 0 ∨ 4 ≤ p) (c : ℕ) :
    gap (p+e) c ↔ gap p (squeeze e c) := by
  unfold gap squeeze
  split <;> omega

theorem family_ok {loop : Bool} (big : 3 ≤ k)
    (c : certified (3*k) loop w = true)
    (hit : showsGap w k = true)
    (flag : e = 0 ∨ (loop = true ∧ 4 ≤ k)) :
    common (3*(k+e)-2) (gap (3*(k+e)-3)) (gap (k+e)) := by
  obtain ⟨l,g⟩ := ready (e:=e) c (by tauto)
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp hit
  refine ⟨build w e,by omega,fun z => ?_⟩
  rw [g,show 3*(k+e)-3 = 3*k-3+3*e by omega]
  constructor
  · intro j
    rw [bigger (by omega : 3*e = 0 ∨ 4 ≤ 3*k-3),gap_ok a,normal_iff]
    exact exists_congr fun i => and_congr_right fun v =>
      and_congr_right fun _ => by simp only [stretch,extra,if_pos v]
  intro j
  rw [bigger (by omega : e = 0 ∨ 4 ≤ k),gap_ok b,minimal_iff]
  exact exists_congr fun i => and_congr_right fun v =>
    and_congr_right fun _ => by simp only [stretch,extra,if_neg (not_lt.mpr v)]

def small3 : Recipe := ([5,3,1,6,6,3,0],[],[])
def small4 : Recipe := ([5,3,1,6,3,1,6,6,3,0],[],[])
def small5 : Recipe := ([5,3,1,6,3,1,6,3,1,6,6,3,0],[],[])
def large : Recipe := ([5,3,1,6,3,1,6,3,1,6,3],[1,6,3],[1,6,6,3,0])

theorem examples :
    (certified 9 false small3 = true ∧ showsGap small3 3 = true) ∧
    (certified 12 false small4 = true ∧ showsGap small4 4 = true) ∧
    (certified 15 false small5 = true ∧ showsGap small5 5 = true) ∧
    (certified 18 true large = true ∧ showsGap large 6 = true) := by decide +kernel

theorem family (pos : 3 ≤ k) :
    common (3*k-2) (gap (3*k-3)) (gap k) := by
  obtain ⟨a,b,c,d⟩ := examples
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|rfl|hi
  · exact family_ok (k:=3) (e:=0) (by decide) a.1 a.2 (Or.inl rfl)
  · exact family_ok (k:=4) (e:=0) (by decide) b.1 b.2 (Or.inl rfl)
  · exact family_ok (k:=5) (e:=0) (by decide) c.1 c.2 (Or.inl rfl)
  rw [show k = 6 + (k-6) by omega]
  exact family_ok (k:=6) (by decide) d.1 d.2 (Or.inr ⟨rfl,by decide⟩)

theorem by_start {m : ℕ} {P Q : Counts} (z : Bool) (h : common m P Q) :
    accepts z m P Q := by
  obtain ⟨w,l,g⟩ := h
  exact ⟨_,⟨w,l,rfl⟩,g z⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
