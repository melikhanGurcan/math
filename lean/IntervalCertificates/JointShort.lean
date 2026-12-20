import IntervalCertificates.JointTerminalExact

/- A four-bit prefix preserves the missing count 2. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section

variable {x y : Record} {i j : Index} {r e n : ℕ} {d : Letter} {s : FilterId}

/-- Repeat bit 4, using three inserted positions in the first projection
    for each inserted position in the second projection. -/
def squeeze (a c : ℕ) : ℕ := if c < 4 then c else max 4 (c-a)

def extra (e : ℕ) (i : Index) : ℕ := if i.val < 4 then 3*e else e

def stretch (e : ℕ) (x : Record) : Record := fun i c => x i (squeeze (extra e i) c)

def flat (x : Record) : Prop := ∀ i, x i 3 ↔ x i 4

theorem stretch_zero (x : Record) : stretch 0 x = x := by
  funext i c
  have u : squeeze (extra 0 i) c = c := by unfold squeeze extra; split_ifs <;> omega
  exact congrArg (x i) u

theorem stretch_next (e : ℕ) (x : Record) : stretch e (stretch 1 x) = stretch (e+1) x := by
  funext i c
  apply congrArg (x i)
  unfold extra squeeze
  split_ifs <;> omega

theorem shift_count (h : e = 0 ∨ flat x) (i : Index) (c : ℕ) (b : Bool) :
    x i (squeeze (extra e i) c) ↔ x i (squeeze (extra e i) (c+b.toNat) - b.toNat) := by
  have alt : squeeze (extra e i) c = squeeze (extra e i) (c+b.toNat) - b.toNat ∨
      (e ≠ 0 ∧ squeeze (extra e i) c = 4 ∧
        squeeze (extra e i) (c+b.toNat) - b.toNat = 3) := by
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;>
      unfold squeeze extra <;> split_ifs <;> omega
  rcases alt with p|⟨a,p,q⟩
  · rw [p]
  rw [p,q]
  exact ((h.resolve_left a) i).symm

theorem commute (d : Letter) (h : e = 0 ∨ flat x) :
    advance (stretch e x) d = stretch e (advance x d) := by
  funext j n
  apply propext
  simp only [stretch,advance]
  have sameSide (i : Index) (b : Bool) (l : link d i j b) : extra e i = extra e j := by
    simp only [extra,Terminal.sides _ _ _ _ l]
  apply or_congr
  · apply and_congr_right
    intro _
    unfold squeeze
    split <;> omega
  constructor
  · rintro ⟨i,b,c,l,v,rfl⟩
    refine ⟨i,b,_,l, (shift_count h i c b).mp v,?_⟩
    rw [sameSide i b l]
    cases b <;> simp [squeeze]
    split_ifs <;> omega
  · rintro ⟨i,b,c,l,v,t⟩
    rw [← sameSide i b l] at t
    have le : b.toNat ≤ n := by unfold squeeze at t; split at t <;> omega
    refine ⟨i,b,n-b.toNat,l,(shift_count h i _ b).mpr ?_,by omega⟩
    rwa [Nat.sub_add_cancel le,t,Nat.add_sub_cancel]

theorem bound_reduce (large : e = 0 ∨ 9 ≤ r) (h : bound s x (r+3*e))
    (a : agree s (stretch e y) x) : bound s y r := by
  intro i hi v c p
  by_cases small : c < 4
  · have q := h i hi v c
    rw [← a i v] at q
    simp only [stretch,squeeze,if_pos small] at q
    specialize q p
    omega
  have q := h i hi v (c+e)
  rw [← a i v] at q
  have eq : squeeze (extra e i) (c+e) = c := by
    unfold squeeze extra
    split_ifs <;> omega
  simp only [stretch,eq] at q
  specialize q p
  omega

def matchesStep (v u : Mask) := atAll 9 fun j =>
  let i := idx 9 (by decide) j
  decide (v i < 2^24 ∧ u i < 2^21) &&
    atAll 24 fun c => (v i).testBit c == (u i).testBit (squeeze (extra 1 i) c)

theorem matchesStep_ok {v u : Mask} (h : matchesStep v u = true) :
    decode v = stretch 1 (decode u) := by
  funext i c
  have z := all_ok _ _ h i.val i.isLt
  dsimp only at z
  rw [idx_val] at z
  obtain ⟨small,eq⟩ := Bool.and_eq_true _ _ |>.mp z
  obtain ⟨a,b⟩ := of_decide_eq_true small
  by_cases short : c < 24
  · exact congrArg (fun t => t = true) (eq_of_beq (all_ok _ _ eq c short))
  have large : 21 ≤ squeeze (extra 1 i) c := by unfold squeeze extra; split_ifs <;> omega
  have l := Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : 24 ≤ c)))
  have r := Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by decide) large))
  simp only [stretch,decode,l,r]

def repeated (u : Mask) := atAll 9 fun j =>
  let i := idx 9 (by decide) j
  (u i).testBit 3 == (u i).testBit 4

variable {u : Mask}

theorem repeated_ok (h : repeated u = true) : flat (decode u) := by
  intro i
  have eq := all_ok _ _ h i.val i.isLt
  dsimp only at eq
  rw [idx_val] at eq
  simp only [decode,eq_of_beq eq]

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
