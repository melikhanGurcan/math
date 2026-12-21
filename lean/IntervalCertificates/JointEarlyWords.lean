import IntervalCertificates.JointShortExact

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Early
open FiniteMasks Short
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/- Rows supported only in classes three and six. -/
def single (p q : ℕ) : Mask := ![0,0,0,p,0,0,q,0,0]

def left (p : ℕ) := 6 ||| (p <<< 1) ||| (p <<< 2) ||| (p <<< 3)

def right (q : ℕ) := 2 ||| (q <<< 1)

def base : List Letter := [5,3,1]
def stepWord : List Letter := [6,3,1]
def skip : List Letter := [6,6,0,0]

theorem start (z : Bool) : run (Terminal.startMask z) base = single 14 2 := by
  apply eqMask_ok
  cases z <;> decide +kernel

theorem moves (p q : ℕ) : run (single p q) stepWord = single (left p) (right q) := by
  funext i
  fin_cases i
  all_goals first | rfl | skip
  all_goals simp [run,stepWord,single,Third.rise,left,right,← Nat.shiftLeft_add]
  · simp only [Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,show (6:ℕ) = 2 ||| (2 <<< 1) by decide]
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_or, show 1+1 = 2 by decide, show 2+1 = 3 by decide]
    grind
  · simp [← Nat.or_assoc]

theorem skip_two (p q : ℕ) : run (single p q) skip = single (p <<< 2) (q <<< 2) := by
  funext i
  fin_cases i
  all_goals first | rfl | skip
  all_goals simp [run,skip,single,Third.rise,← Nat.shiftLeft_add]

def band (w c : ℕ) := 1 ≤ c ∧ c ≤ w

def body (k j : ℕ) : Counts := fun c =>
  band (3*k-4) c ∧ (j ≠ 0 ∨ 3 ≤ c) ∧ (j ≠ 1 ∨ c ≠ 3)

def omitted (k j : ℕ) : Counts := fun c =>
  band k c ∧ c ≠ j+1 ∧ c ≠ j+2

def represents (u : List Letter) (P Q : Counts) : Prop :=
  ∃ p q : ℕ, (∀ z, run (Terminal.startMask z) u = single p q) ∧
    (∀ c, p.testBit c = true ↔ P c) ∧ (∀ c, q.testBit c = true ↔ Q c)

def repeatWord (u : List Letter) (n : ℕ) : List Letter :=
  Nat.rec (motive := fun _ => List Letter) u (fun _ w => w ++ stepWord) n

theorem repeatLength (u : List Letter) (n : ℕ) :
    (repeatWord u n).length = u.length + 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show repeatWord u (n+1) = repeatWord u n ++ stepWord from rfl,
        List.length_append,ih,show stepWord.length = 3 from rfl]
    omega

theorem singleBit (n : ℕ) : (2:ℕ).testBit n = true ↔ n = 1 := by
  change (2^1:ℕ).testBit n = true ↔ _
  rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem secondBit (n : ℕ) : (6:ℕ).testBit n = true ↔ n = 1 ∨ n = 2 := by
  change (2 ||| 2^2:ℕ).testBit n = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true,singleBit,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm (a:=2)]

theorem seed : represents base (band 3) (band 1) := by
  refine ⟨14,2,start,fun n => ?_,fun n => ?_⟩
  · change (6 ||| 2^3:ℕ).testBit n = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,secondBit,Nat.testBit_two_pow,decide_eq_true_eq]
    unfold band
    omega
  rw [singleBit]
  unfold band
  omega

variable {u : List Letter} {P Q : Counts}

theorem repeatStep (h : represents u P Q) :
    represents (u ++ stepWord)
      (fun c => c = 1 ∨ c = 2 ∨ (1 ≤ c ∧ P (c-1)) ∨
        (2 ≤ c ∧ P (c-2)) ∨ (3 ≤ c ∧ P (c-3)))
      (fun c => c = 1 ∨ (1 ≤ c ∧ Q (c-1))) := by
  obtain ⟨p,q,g,x,y⟩ := h
  refine ⟨left p,right q,fun z => ?_,fun n => ?_,fun n => ?_⟩
  · rw [show run (Terminal.startMask z) (u ++ stepWord) =
        run (run (Terminal.startMask z) u) stepWord from List.foldl_append,g,moves]
  · simp only [left,Nat.testBit_or,Bool.or_eq_true,secondBit,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,x,or_assoc]
  simp only [right,Nat.testBit_or,Bool.or_eq_true,singleBit,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,y]

theorem initialRun (a : ℕ) :
    represents (repeatWord base a) (band (3*a+3)) (band (a+1)) := by
  induction a with
  | zero => exact seed
  | succ a ih =>
    have g := repeatStep ih
    convert g using 1
    all_goals funext n; apply propext; unfold band; omega

theorem insertPair (a : ℕ) :
    represents (repeatWord base a ++ skip) (body (a+3) 0) (omitted (a+3) 0) := by
  obtain ⟨p,q,g,x,y⟩ := initialRun a
  refine ⟨p <<< 2,q <<< 2,fun z => ?_,fun n => ?_,fun n => ?_⟩
  · rw [show run (Terminal.startMask z) (repeatWord base a ++ skip) =
        run (run (Terminal.startMask z) (repeatWord base a)) skip from List.foldl_append,g,skip_two]
  · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,x,body,band]
    omega
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,y,omitted,band]
  omega

def exampleWord (a j : ℕ) := repeatWord (repeatWord base a ++ skip) j

theorem exampleLength (a j : ℕ) : (exampleWord a j).length = 3*(a+j+3)-2 := by
  rw [exampleWord,repeatLength,List.length_append,repeatLength,
    show base.length = 3 from rfl,show skip.length = 4 from rfl]
  omega

theorem twoRuns (a j : ℕ) :
    represents (exampleWord a j) (body (a+j+3) j) (omitted (a+j+3) j) := by
  induction j with
  | zero => exact insertPair a
  | succ j ih =>
    have g := repeatStep ih
    convert g using 1
    · funext n
      apply propext
      unfold body band
      omega
    funext n
    apply propext
    unfold omitted band
    omega

theorem asWord (h : represents u P Q) : ∀ z, out (u.foldl advance (initial z)) P Q := by
  obtain ⟨p,q,g,x,y⟩ := h
  intro z
  rw [← Terminal.start_ok,run_eq,g]
  constructor
  · intro c
    rw [← normal_iff,show normal (single p q) = p by simp [single,normal]]
    exact (x c).symm
  intro c
  rw [← minimal_iff,show FiniteMasks.minimal (single p q) = q by simp [single,FiniteMasks.minimal]]
  exact (y c).symm

variable {j k m : ℕ}

theorem adjacent (big : j+3 ≤ k) :
    common (3*k-2) (body k j) (omitted k j) := by
  have h := twoRuns (k-j-3) j
  have l := exampleLength (k-j-3) j
  rw [show k-j-3+j+3 = k by omega] at h l
  exact ⟨_,l,asWord h⟩

theorem top (big : j+3 ≤ k) :
    body k j (3*k-4) ∧ omitted k j k := by
  unfold body omitted band
  omega

theorem later (z : Bool) (big : j+3 ≤ k) (l : 3*k-2 ≤ m) :
    accepts z m (body k j) (omitted k j) :=
  Terminal.later (by omega) l (by_start z (adjacent big))

theorem earlier (z : Bool) (big : j+3 ≤ k)
    (h : accepts z m (body k j) (omitted k j)) : 3*k-4 ≤ m :=
  Terminal.length_needed h (top big).1

theorem separates {a b : ℕ} (small : a < b) (big : b+3 ≤ k) :
    omitted k a ≠ omitted k b := by
  intro h
  have hit : omitted k b (a+1) := by unfold omitted band; omega
  rw [← h] at hit
  exact hit.2.1 rfl

theorem other (big : j+3 ≤ k) : body k j ≠ gap (3*k-3) := by
  intro h
  have hit : gap (3*k-3) (3*k-3) := by unfold gap; omega
  rw [← h] at hit
  unfold body band at hit
  omega

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Early
