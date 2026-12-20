import IntervalCertificates.JointGrowth

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks

abbrev Mask := Index → ℕ
inductive Expr
| zero
| one
| var (i : Index) (b : Bool)
| join (u v : Expr)

noncomputable section

def Expr.eval (x : Mask) : Expr → ℕ :=
  Expr.rec (motive := fun _ => ℕ) 0 2 (fun i b => x i <<< b.toNat)
    (fun _ _ a b => a ||| b)

def Expr.code : Expr → ℕ :=
  Expr.rec (motive := fun _ => ℕ) 0 2 (fun i b => 2 ^ (2+2*i.val+b.toNat))
    (fun _ _ a b => a ||| b)

def prog : Letter → Index → Expr :=
  ![![.zero,.zero,(.var 0 false),(.join (.join (.join (.var 0 true) (.var 1 false)) (.var 1 true)) (.var 2 false)),.zero,.zero,(.join (.join (.join (.join (.var 4 true) (.var 5 false)) (.var 7 false)) (.var 8 false)) (.var 8 true)),(.var 4 false),.zero],
   ![.zero,.zero,(.var 0 false),(.join (.join (.join (.join (.join .one (.var 0 true)) (.var 1 false)) (.var 1 true)) (.var 2 false)) (.var 2 true)),.zero,.zero,(.join (.join (.join .one (.var 5 false)) (.var 7 false)) (.var 8 false)),(.var 4 false),.zero],
   ![.zero,.zero,(.var 0 false),(.join (.join (.join (.join (.join (.join .one (.var 0 true)) (.var 1 false)) (.var 1 true)) (.var 2 false)) (.var 2 true)) (.var 3 true)),.zero,.zero,(.join (.join (.join (.join .one (.var 5 false)) (.var 6 true)) (.var 7 false)) (.var 8 false)),(.var 4 false),.zero],
   ![.zero,.zero,(.join (.join .one (.var 0 false)) (.var 0 true)),(.join (.join (.join (.join (.var 1 false) (.var 1 true)) (.var 2 false)) (.var 2 true)) (.var 3 true)),.zero,.zero,(.join (.join (.join (.var 5 false) (.var 6 true)) (.var 7 false)) (.var 8 false)),(.join .one (.var 4 false)),.zero],
   ![.zero,(.join (.join (.join (.join .one (.var 0 true)) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.var 0 false) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.join (.var 1 false) (.var 1 true)) (.var 2 false)) (.var 2 true)) (.var 3 true)),.zero,(.join (.join (.var 6 true) (.var 7 true)) (.var 8 true)),(.join (.join (.join (.var 5 false) (.var 6 true)) (.var 7 false)) (.var 8 false)),(.var 4 false),.one],
   ![.one,(.join (.join (.join (.var 0 true) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.var 0 false) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.join (.var 1 false) (.var 1 true)) (.var 2 false)) (.var 2 true)) (.var 3 true)),.one,(.join (.join (.var 6 true) (.var 7 true)) (.var 8 true)),(.join (.join (.join (.var 5 false) (.var 6 true)) (.var 7 false)) (.var 8 false)),(.var 4 false),.zero],
   ![(.join (.join (.join (.var 0 true) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.var 0 true) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.var 0 false) (.var 1 true)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.join (.var 1 false) (.var 1 true)) (.var 2 false)) (.var 2 true)) (.var 3 true)),(.join (.join (.join (.var 4 true) (.var 6 true)) (.var 7 true)) (.var 8 true)),(.join (.join (.var 6 true) (.var 7 true)) (.var 8 true)),(.join (.join (.join (.var 5 false) (.var 6 true)) (.var 7 false)) (.var 8 false)),(.var 4 false),.zero]]

def step (x : Mask) (d : Letter) : Mask := fun j => (prog d j).eval x

def atAll (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i) n

structure Table where
  n : ℕ
  col : Index → ℕ

def field (x w i : ℕ) : ℕ := (x >>> (w*i)) % (2^w)

def Table.row (a : Table) (i : ℕ) : Mask := fun j => field (a.col j) 8 i

def idx (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt i hn⟩

def eqMask (x y : Mask) : Bool := atAll 9 fun k =>
  let j := idx 9 (by decide) k
  x j == y j

def checkNext (a b : Table) (p : ℕ) (i : ℕ) : Bool := atAll 7 fun t =>
  let d : Letter := idx 7 (by decide) t
  let v := field p 12 (7*i+t)
  decide (v < b.n) && eqMask (step (a.row i) d) (b.row v)

def decode (x : Mask) : Record := fun i c => (x i).testBit c = true

theorem eval_iff (e : Expr) (x : Mask) (n : ℕ) :
    (e.eval x).testBit n = true ↔
    (e.code.testBit 1 = true ∧ n = 1) ∨
    ∃ i b c, e.code.testBit (2+2*i.val+Bool.toNat b) = true ∧
      decode x i c ∧ n = c + b.toNat := by
  induction e with
  | zero => simp [Expr.eval,Expr.code]
  | one =>
    have two (i : Index) (b : Bool) : (2 : ℕ).testBit (2+2*i.val+b.toNat) = false :=
      Nat.testBit_lt_two_pow ((show (2:ℕ) < 2^2 by decide).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h : (2:ℕ).testBit n = true ↔ n = 1 := by
      change (2^1 : ℕ).testBit n = true ↔ _
      rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
    simp [Expr.eval,Expr.code,two,h,show (2:ℕ).testBit 1 = true by decide]
  | var i b =>
    simp only [Expr.eval,Expr.code,Nat.testBit_two_pow,Nat.testBit_shiftLeft,
      decide_eq_true_eq,Bool.and_eq_true,decode]
    constructor
    · rintro ⟨h,t⟩
      exact Or.inr ⟨i,b,n-b.toNat,rfl,t,by omega⟩
    · rintro (⟨h,_⟩|⟨j,b',c,h,v,rfl⟩)
      · omega
      have hb : b = b' := by cases b <;> cases b' <;> simp at * <;> omega
      subst b'
      have hi : i = j := Fin.ext (by omega)
      subst j
      simpa using v
  | join u v hu hv =>
    rw [show Expr.eval x (Expr.join u v) = u.eval x ||| v.eval x from rfl,
      show (Expr.join u v).code = u.code ||| v.code from rfl]
    simp only [Nat.testBit_or,Bool.or_eq_true,hu,hv]
    grind

theorem prog_ok : ∀ d j, (prog d j).code = codes d j := by decide +kernel

theorem step_eq (x : Mask) (d : Letter) : decode (step x d) = advance (decode x) d := by
  funext j n
  apply propext
  unfold decode step advance link
  exact (prog_ok d j) ▸ eval_iff (prog d j) x n

theorem all_ok (n : ℕ) (f : ℕ → Bool) (ok : atAll n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i; omega
  | succ n ih =>
    change (atAll n f && f n) = true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp ok
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
    · exact b
    exact ih a i lt

theorem idx_val {n : ℕ} (hn : 0 < n) (i : Fin n) : idx n hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem eqMask_ok {x y : Mask} (h : eqMask x y = true) : x = y := by
  funext i
  unfold eqMask at h
  have v := all_ok _ _ h i.val i.isLt
  simpa [idx_val] using v

def checkBack (a b : Table) (p : ℕ) (i : ℕ) : Bool :=
  let v := field p 14 i
  decide (v/7 < a.n) && eqMask (step (a.row (v/7)) (idx 7 (by decide) v)) (b.row i)

def exactLayer (z : Bool) (n : ℕ) (a : Table) : Prop :=
  ∀ x, reached z n x ↔ ∃ i, i < a.n ∧ decode (a.row i) = x

theorem reached_step (z : Bool) (n : ℕ) (x : Record) :
    reached z (n+1) x ↔ ∃ y d, reached z n y ∧ advance y d = x := by
  constructor
  · rintro ⟨u,e,rfl⟩
    induction u using List.reverseRecOn with
    | nil => simp at e
    | append_singleton u d =>
      exact ⟨_,d,⟨u,by simpa using e,rfl⟩,List.foldl_concat .. |>.symm⟩
  · rintro ⟨y,d,⟨u,rfl,rfl⟩,rfl⟩
    exact ⟨u++[d],by simp,List.foldl_concat ..⟩

theorem nextLayer {z : Bool} {n : ℕ} {a b : Table} (old : exactLayer z n a) (p q : ℕ)
    (fwd : atAll a.n (checkNext a b p) = true)
    (rev : atAll b.n (checkBack a b q) = true) :
    exactLayer z (n+1) b := by
  intro x
  rw [reached_step]
  constructor
  · rintro ⟨y,d,h,rfl⟩
    obtain ⟨i,lt,rfl⟩ := (old _).mp h
    have e := all_ok _ _ fwd i lt
    unfold checkNext at e
    have v := all_ok _ _ e d.val d.isLt
    dsimp only at v
    rw [idx_val] at v
    obtain ⟨l,m⟩ := Bool.and_eq_true _ _ |>.mp v
    exact ⟨_,of_decide_eq_true l,by rw [← eqMask_ok m,step_eq]⟩
  · rintro ⟨i,lt,rfl⟩
    have v := all_ok _ _ rev i lt
    unfold checkBack at v
    dsimp only at v
    obtain ⟨l,m⟩ := Bool.and_eq_true _ _ |>.mp v
    rw [← eqMask_ok m,step_eq]
    exact ⟨_,_,(old _).mpr ⟨_,of_decide_eq_true l,rfl⟩,rfl⟩

theorem appendCheck (m n : ℕ) (f : ℕ → Bool)
    (a : atAll m f = true) (b : atAll n (fun i => f (i+m)) = true) : atAll (m+n) f = true := by
  induction n with
  | zero => exact a
  | succ n ih =>
    change (atAll n _ && f (n+m)) = true at b
    rw [Bool.and_eq_true] at b
    change (atAll (m+n) f && f (m+n)) = true
    rw [Nat.add_comm n m] at b
    exact Bool.and_eq_true _ _ |>.mpr ⟨ih b.1,b.2⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
