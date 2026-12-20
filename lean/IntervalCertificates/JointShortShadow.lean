import IntervalCertificates.JointShortTransfer

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section

/- A second finite simulation. Only the low bits of the first
   projection require two directions. The second projection stores
   certified lower information, even after the first cycle. -/

def full (r : ℕ) (s : FilterId) (x : Record) :=
  r = 0 ∨ ∃ i, i.val < 4 ∧ available s i ∧ x i r

def low (r e : ℕ) (s : FilterId) (u x : Record) :=
  ∀ i, i.val < 4 → available s i →
    (∀ c, c ≤ 2 → (u i c ↔ x i c)) ∧ (x i (r+3*e) → u i r)

def lower (e : ℕ) (s : FilterId) (u x : Record) :=
  ∀ i, 4 ≤ i.val → available s i → ∀ c, u i c → x i (c+e)

def trial (e : ℕ) (s : FilterId) (u x : Record) :=
  ∀ i, 4 ≤ i.val → available s i → ∀ c, u i c → e = 0 ∨ 2 ≤ c → x i (c+e)

def shadows (r e : ℕ) (a : Rows) :=
  ∀ z s x, reached z (r+3*e) x → bound s x (r+3*e+3) → full (r+3*e) s x →
    ∃ u ∈ a s, low r e s (decode u) x ∧ lower e s (decode u) x

variable {r e f : ℕ} {s : FilterId} {x y : Record} {d : Letter} {z : Bool}

theorem full_back (hx : reached z r x) (hf : full (r+1) s (advance x d)) :
    full r (prev d s) x := by
  by_cases h : r = 0
  · exact Or.inl h
  rcases hf with h' | ⟨i,hi,v,hc⟩
  · omega
  rcases hc with ⟨_,eq⟩ | ⟨j,b,c,l,g,t⟩
  · omega
  have lim := Third.length_bound hx j c g
  have a : c = r := by cases b <;> simp at t <;> omega
  exact Or.inr ⟨j,(Terminal.sides _ _ _ _ l).mpr hi,incoming d s j i b v l,a ▸ g⟩

theorem next_low (hx : reached z (r+3*e) x) (a : low r e (prev d s) y x) :
    low (r+1) e s (advance y d) (advance x d) := by
  intro i hi v
  constructor
  · intro c lim
    unfold advance
    apply or_congr_right
    constructor
    · rintro ⟨j,b,k,l,g,t⟩
      exact ⟨j,b,k,l,((a j ((Terminal.sides _ _ _ _ l).mpr hi)
        (incoming d s j i b v l)).1 k (by omega)).mp g,t⟩
    rintro ⟨j,b,k,l,g,t⟩
    exact ⟨j,b,k,l,((a j ((Terminal.sides _ _ _ _ l).mpr hi)
      (incoming d s j i b v l)).1 k (by omega)).mpr g,t⟩
  rintro (⟨b,h⟩ | ⟨j,b,c,l,g,t⟩)
  · exact Or.inl ⟨b,by omega⟩
  have lim := Third.length_bound hx j c g
  have ct : c = r + 3*e := by cases b <;> simp at t <;> omega
  have w := (a j ((Terminal.sides _ _ _ _ l).mpr hi) (incoming d s j i b v l)).2 (ct ▸ g)
  exact Or.inr ⟨j,b,r,l,w,by omega⟩

theorem next_lower (a : lower e (prev d s) y x) :
    trial e s (advance y d) (advance x d) := by
  intro i hi v c h guard'
  rcases h with ⟨b,t⟩ | ⟨j,b,k,l,g,t⟩
  · exact Or.inl ⟨b,by omega⟩
  have hj : 4 ≤ j.val := by have := Terminal.sides _ _ _ _ l; omega
  exact Or.inr ⟨j,b,k+e,l,a j hj (incoming d s j i b v l) k g,by omega⟩

def compare (r d : ℕ) (lifted : Bool) (s : FilterId) (u v : Mask) : Bool :=
  atAll 9 fun k =>
    let i := idx 9 (by decide) k
    !(decide (available s i)) ||
    if i.val < 4 then
      ((u i &&& 7) == (v i &&& 7)) && (!(u i).testBit (r+3*d) || (v i).testBit r)
    else
      ((v i &&& (u i >>> d)) == v i) &&
        (!lifted || (!(v i).testBit 0 && !(v i).testBit 1))

variable {u v : Mask} {fwd : Bool}

theorem compare_ok (lo : low (r+3*f) e s (decode u) x)
    (hi : trial e s (decode u) x) (flag : e = 0 ∨ fwd = true)
    (h : compare r f fwd s u v = true) :
    low r (e+f) s (decode v) x ∧ lower (e+f) s (decode v) x := by
  have check (i : Index) (hv : available s i) := all_ok _ _ h i.val i.isLt
  constructor
  · intro i pi hv
    have z := check i hv
    dsimp only at z
    simp only [idx_val,if_pos pi,hv,decide_true,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.or_eq_true] at z
    have m := eq_of_beq z.1
    constructor
    · intro c hc
      have seven : (7:ℕ).testBit c = true := by
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl|rfl|rfl <;> decide
      have b := congrArg (fun t : ℕ => t.testBit c) m
      simp only [Nat.testBit_and,seven,Bool.and_true] at b
      exact (show decode v i c ↔ decode u i c by simp only [decode,b]).trans ((lo i pi hv).1 c hc)
    intro g
    rw [show r+3*(e+f) = r+3*f+3*e by omega] at g
    have p := (lo i pi hv).2 g
    rcases z.2 with a | a
    · simp only [decode] at p
      simp [p] at a
    exact a
  intro i pi hv c g
  have z := check i hv
  dsimp only at z
  simp only [idx_val,if_neg (not_lt.mpr pi),hv,decide_true,Bool.not_true,
    Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at z
  have b := congrArg (fun t : ℕ => t.testBit c) (eq_of_beq z.1)
  change (v i).testBit c = true at g
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,g,Bool.true_and] at b
  have ht : e = 0 ∨ 2 ≤ c+f := by
    rcases flag with h0|rfl
    · exact Or.inl h0
    have z' := z.2.resolve_left (by decide)
    by_cases h0 : c = 0
    · subst c; rw [g] at z'; simp at z'
    by_cases h1 : c = 1
    · subst c; rw [g] at z'; simp at z'
    omega
  rw [show c+(e+f) = c+f+e by omega]
  rw [Nat.add_comm f] at b
  exact hi i pi hv _ b ht

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
