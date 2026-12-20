import IntervalCertificates.JointFiniteTests

/- For each row and each nonempty filter a cell either points to a
   matching free row, or identifies a live coordinate whose count
   contradicts the backward credit bound. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks

def liveEq (s : FilterId) (x y : Mask) := atAll 9 fun k =>
  let j := idx 9 (by decide) k
  !(decide (available s j)) || x j == y j

def checkFilter (a b : Table) (s : FilterId) (p i : ℕ) : Bool :=
  let w := field p 12 i
  if w < a.n then liveEq s (b.row i) (a.row w)
  else
    let j := idx 9 (by decide) w
    decide (4 ≤ j.val ∧ available s j ∧ 2^((7+allowance j)/3+1) ≤ b.row i j)

variable {a b : Table} {s : FilterId} {x y : Mask}

theorem liveEq_ok (h : liveEq s x y = true) : agree s (decode x) (decode y) := by
  intro j l
  unfold liveEq at h
  have f := all_ok _ _ h j.val j.isLt
  dsimp only at f
  rw [idx_val,Bool.or_eq_true] at f
  rcases f with v|v
  · simp [l] at v
  funext c
  unfold decode
  rw [eq_of_beq v]

def filterTest (s : FilterId) : Prop := ∀ x, reached true 7 x → bound s x 7 →
  ∃ y, reached false 7 y ∧ agree s x y

theorem filterStep (u : exactLayer false 7 a) (v : exactLayer true 7 b) (w : ℕ)
    (h : atAll b.n (checkFilter a b s w) = true) : filterTest s := by
  intro x r cap
  obtain ⟨i,l,rfl⟩ := (v _).mp r
  have f := all_ok _ _ h i l
  unfold checkFilter at f
  dsimp only at f
  split at f
  · rename_i h'
    exact ⟨_,(u _).mpr ⟨_,h',rfl⟩,liveEq_ok f⟩
  · obtain ⟨a',b',bad⟩ := of_decide_eq_true f
    have t := cap _ a' b'
    apply False.elim
    apply Nat.not_lt.mpr bad
    apply pow_bound
    intro c q
    have := t c q
    omega

theorem filterNil (u : exactLayer false 7 a) (pos : 0 < a.n) : filterTest 0 := by
  intro _ _ _
  refine ⟨_, (u _).mpr ⟨_,pos,rfl⟩, ?_⟩
  exact fun j h => ((show ∀ j, ¬ available 0 j by decide) j h).elim

end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
