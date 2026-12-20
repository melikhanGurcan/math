import IntervalCertificates.JointTerminalRead

/- Explicit witnesses for both starts. Every extension by one block
   preserves the flat part and repeats the growth of the two masks. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

def family (b : Bool) : ℕ → List Letter :=
  Nat.rec (motive := fun _ => List Letter)
    (if b then [5,3,1,6,3,1] else [3,1,6,3,1])
    (fun _ w => w ++ [6,3,1])

def startMask (z : Bool) : Mask :=
  fun i => if z = false ∧ i.val < 7 then 1 else 0

def after (z b : Bool) (e : ℕ) : Mask :=
  (family b e).foldl Third.rise (startMask z)

theorem start_ok (z : Bool) : decode (startMask z) = initial z := by
  funext i c
  unfold decode initial startMask
  split
  · rename_i h
    rw [← show (2:ℕ)^0 = 1 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]
    simp [h.1,h.2,eq_comm]
  rename_i h
  simp
  tauto

theorem after_ok (z b : Bool) (e : ℕ) :
    (family b e).foldl advance (initial z) = decode (after z b e) := by
  rw [← start_ok]
  unfold after
  generalize family b e = w
  generalize startMask z = u
  induction w generalizing u with
  | nil => rfl
  | cons d w ih =>
    rw [List.foldl_cons,List.foldl_cons,← step_eq,← Third.rise_eq,ih]

theorem length_family (b : Bool) (e : ℕ) :
    (family b e).length = 5+b.toNat+3*e := by
  induction e with
  | zero => cases b <;> rfl
  | succ e ih =>
    rw [show family b (e+1) = family b e ++ [6,3,1] from rfl, List.length_append, ih]
    simp
    omega

def cycleTest (u : Mask) :=
  let v := Third.rise u 6
  let w := Third.rise v 3
  repeated u && repeated v && repeated w && matchesStep (Third.rise w 1) u

theorem witness_checks : ∀ z b, presents (after z b 0) (5+b.toNat) 2 = true ∧
    presents (after z b 1) (8+b.toNat) 3 = true ∧ cycleTest (after z b 1) = true := by
  decide +kernel

theorem advance_scaled {u : Mask} (e : ℕ) (d : Letter) (h : repeated u = true) :
    advance (stretch e (decode u)) d = stretch e (decode (Third.rise u d)) := by
  rw [Third.rise_eq,step_eq,commute d (Or.inr (repeated_ok h))]

theorem each_block (z b : Bool) (e : ℕ) :
    (family b (e+1)).foldl advance (initial z) = stretch e (decode (after z b 1)) := by
  induction e with
  | zero => rw [after_ok,stretch_zero]
  | succ e ih =>
    have ok := (witness_checks z b).2.2
    simp only [cycleTest,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨h,v⟩,w⟩,a⟩ := ok
    rw [show family b (e+1+1) = family b (e+1) ++ [6,3,1] from rfl, List.foldl_append, ih]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [advance_scaled e 6 h,advance_scaled e 3 v,advance_scaled e 1 w,
      matchesStep_ok a,stretch_next]

theorem words (z b : Bool) (e : ℕ) :
    out ((family b e).foldl advance (initial z))
      (positive (5+b.toNat+3*e)) (positive (2+e)) := by
  cases e with
  | zero =>
    rw [after_ok]
    exact read_ok (witness_checks z b).1
  | succ e =>
    rw [each_block,show 5+b.toNat+3*(e+1) = 8+b.toNat+3*e by omega,
      show 2+(e+1) = 3+e by omega]
    exact scaled (read_ok (witness_checks z b).2.1) (by omega)

theorem attain (z b : Bool) {k : ℕ} (big : 2 ≤ k) :
    accepts z (3*k-1+b.toNat) (positive (3*k-1+b.toNat)) (positive k) := by
  have h := words z b (k-2)
  rw [show 5+b.toNat+3*(k-2) = 3*k-1+b.toNat by omega,show 2+(k-2) = k by omega] at h
  exact ⟨_,⟨family b (k-2),by rw [length_family]; omega,rfl⟩,h⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
