import IntervalCertificates.JointFiniteMasks

/- Interface between the finite mask tests and the quantified statements.
   The witness for a successful cell is an index in a previously verified
   table. No witness is assumed to be in range, even for a truncated row. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks

def normal (x : Mask) := x 0 ||| x 1 ||| x 2 ||| x 3
def minimal (x : Mask) := x 4 ||| x 6 ||| x 7 ||| x 8

theorem normal_iff (x : Mask) (c : ℕ) :
    (normal x).testBit c = true ↔ ∃ i, i.val < 4 ∧ available 2 i ∧ decode x i c := by
  simp only [normal,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,by decide,by decide,h⟩
    · exact ⟨1,by decide,by decide,h⟩
    · exact ⟨2,by decide,by decide,h⟩
    · exact ⟨3,by decide,by decide,h⟩
  · rintro ⟨i,h,_,e⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> first | decide | contradiction
    rcases hi with rfl|rfl|rfl|rfl <;> unfold decode at e <;> tauto

theorem minimal_iff (x : Mask) (c : ℕ) :
    (minimal x).testBit c = true ↔ ∃ i, 4 ≤ i.val ∧ available 2 i ∧ decode x i c := by
  simp only [minimal,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨4,by decide,by decide,h⟩
    · exact ⟨6,by decide,by decide,h⟩
    · exact ⟨7,by decide,by decide,h⟩
    · exact ⟨8,by decide,by decide,h⟩
  · rintro ⟨i,h,a,e⟩
    have b : i ≠ 5 := by rintro rfl; exact (show ¬ available 2 5 by decide) a
    have hi : i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by fin_cases i <;> first | decide | contradiction
    rcases hi with rfl|rfl|rfl|rfl <;> unfold decode at e <;> tauto

theorem pow_bound {x k : ℕ} (h : ∀ c, x.testBit c = true → c ≤ k) :
    x < 2^(k+1) := by
  have q : x % 2^(k+1) = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : i < k+1
    · simp [e]
    have u : x.testBit i = false := by
      cases v : x.testBit i with
      | false => rfl
      | true => have := h _ v; omega
    simp [u]
  exact q ▸ Nat.mod_lt x (show 0 < 2^(k+1) by positivity)

def outputMatch (x y : Mask) : Bool := (normal x == normal y) && (minimal x == minimal y)

variable {a b : Table} {P Q : Counts} {x y : Mask} {p q n k : ℕ}

theorem transfer (h : out (decode x) P Q) (e : outputMatch x y = true) : out (decode y) P Q := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
  constructor
  · intro c
    rw [h.1,← normal_iff,← normal_iff,eq_of_beq a]
  · intro c
    rw [h.2,← minimal_iff,← minimal_iff,eq_of_beq b]

def checkEarly (a b : Table) (p i : ℕ) : Bool :=
  let v := field p 12 i
  (normal (a.row i)).testBit 0 || (decide (v < b.n) && outputMatch (a.row i) (b.row v))

def checkLittle (a b : Table) (k p i : ℕ) : Bool :=
  let v := field p 12 i
  decide (2^(k+1) ≤ minimal (a.row i)) || (decide (v < b.n) && outputMatch (a.row i) (b.row v))

theorem earlyStep (u : exactLayer false n a) (v : exactLayer false (n+1) b) (w : ℕ)
    (h : atAll a.n (checkEarly a b w) = true) (nz : ¬ P 0)
    (e : accepts false n P Q) : accepts false (n+1) P Q := by
  obtain ⟨x,r,o⟩ := e
  obtain ⟨i,l,rfl⟩ := (u _).mp r
  have f := all_ok _ _ h i l
  unfold checkEarly at f
  dsimp only at f
  rw [Bool.or_eq_true,Bool.and_eq_true] at f
  rcases f with t|⟨lt,m⟩
  · exact (nz ((o.1 _).mpr ((normal_iff ..).mp t))).elim
  exact ⟨_,(v _).mpr ⟨_,of_decide_eq_true lt,rfl⟩,transfer o m⟩

theorem littleStep (u : exactLayer true (3*k) a) (v : exactLayer false (3*k) b) (w : ℕ)
    (h : atAll a.n (checkLittle a b k w) = true) (cap : ∀ c, Q c → c ≤ k)
    (e : accepts true (3*k) P Q) : accepts false (3*k) P Q := by
  obtain ⟨x,r,o⟩ := e
  obtain ⟨i,l,rfl⟩ := (u _).mp r
  have f := all_ok _ _ h i l
  unfold checkLittle at f
  dsimp only at f
  rw [Bool.or_eq_true,Bool.and_eq_true] at f
  rcases f with t|⟨lt,m⟩
  · have g : minimal (a.row i) < 2^(k+1) :=
      pow_bound fun c q => cap _ ((o.2 _).mpr ((minimal_iff ..).mp q))
    exact (Nat.not_le.mpr g (of_decide_eq_true t)).elim
  exact ⟨_,(v _).mpr ⟨_,of_decide_eq_true lt,rfl⟩,transfer o m⟩

theorem extendStep (u : exactLayer false 7 a) (w : ℕ)
    (h : atAll a.n (checkBack a a w) = true) : extension := by
  intro x hx
  obtain ⟨i,l,rfl⟩ := (u _).mp hx
  have f := all_ok _ _ h i l
  unfold checkBack at f
  dsimp only at f
  obtain ⟨lt,m⟩ := Bool.and_eq_true _ _ |>.mp f
  rw [← eqMask_ok m,step_eq,reached_step]
  exact ⟨_,_,(u _).mpr ⟨_,of_decide_eq_true lt,rfl⟩,rfl⟩
end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
