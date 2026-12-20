import IntervalCertificates.JointTerminal

/- A row list needs to cover only the states that can still attain
   the target. No claim that the local pruning test is sufficient. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

abbrev Rows := FilterId → List Mask

def cover (r e : ℕ) (a : Rows) : Prop :=
  ∀ s x, reached true (r+3*e) x → bound s x (r+3*e) → high (r+3*e) s x →
    ∃ u ∈ a s, agree s (stretch e (decode u)) x

def repeated (u : Mask) := atAll 9 fun j =>
  let i := idx 9 (by decide) j
  (u i).testBit 2 == (u i).testBit 3

def largeEnough (r : ℕ) (s : FilterId) (u : Mask) :=
  decide (r < 2 ∨ ∃ i : Index, i.val < 4 ∧ available s i ∧ 2^(r-1) ≤ u i)

def good (r : ℕ) (s : FilterId) (u : Mask) := largeEnough r s u && decide (affordable r s u)

def test (r : ℕ) (repeatBits : Bool) (a t : Rows) (s : FilterId) (d : Letter) :=
  (a (prev d s)).all fun u =>
    let v := Third.rise u d
    (!repeatBits || repeated u) &&
      (!good (r+1) s v || (t s).any (liveEq s v))

variable {u : Mask} {r e : ℕ} {s : FilterId} {a t : Rows} {f : Bool}

theorem repeated_ok (h : repeated u = true) : flat (decode u) := by
  intro i
  have eq := all_ok _ _ h i.val i.isLt
  dsimp only at eq
  rw [idx_val] at eq
  simp only [decode,eq_of_beq eq]

theorem large_ok (h : high r s (decode u)) : largeEnough r s u = true := by
  apply decide_eq_true
  rcases h with t | ⟨i,hi,v,c,b,p⟩
  · exact Or.inl t
  refine Or.inr ⟨i,hi,v,?_⟩
  by_contra l
  have z := (lt_of_not_ge l).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : r-1 ≤ c))
  exact Bool.noConfusion (b.symm.trans (Nat.testBit_lt_two_pow z))

theorem advance_rows (old : cover r e a) (flag : e = 0 ∨ (f = true ∧ 6 ≤ r))
    (checks : ∀ s d, test r f a t s d = true) : cover (r+1) e t := by
  intro s y hy by' high'
  rw [show r+1+3*e = r+3*e+1 by omega] at hy by' high'
  obtain ⟨x,d,hx,rfl⟩ := (reached_step ..).mp hy
  obtain ⟨u,hu,cor⟩ := old _ _ hx (back by') (high_back high')
  have z := List.all_eq_true.mp (checks s d) u hu
  dsimp only at z
  obtain ⟨first,second⟩ := Bool.and_eq_true _ _ |>.mp z
  have regular : e = 0 ∨ flat (decode u) := by
    rcases flag with l | ⟨rfl,_⟩
    · exact Or.inl l
    exact Or.inr (repeated_ok (by simpa using first))
  have eq : agree s (stretch e (decode (Third.rise u d))) (advance x d) := by
    rw [Third.rise_eq,step_eq,← commute d regular]
    exact shift cor
  rw [show r+3*e+1 = r+1+3*e by omega] at by' high'
  have g : good (r+1) s (Third.rise u d) = true :=
    (Bool.and_eq_true _ _).mpr ⟨large_ok (high_reduce high' eq),
      decide_eq_true (affordable_iff.mpr (bound_reduce (by omega) by' eq))⟩
  rw [g] at second
  obtain ⟨v,hv,m⟩ := List.any_eq_true.mp (show (t s).any (liveEq s (Third.rise u d)) = true
    from second)
  refine ⟨v,hv,?_⟩
  intro i hi
  rw [← eq i hi]
  funext c
  exact congrFun (liveEq_ok m i hi).symm _

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
