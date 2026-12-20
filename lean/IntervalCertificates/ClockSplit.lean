import IntervalCertificates.ClockCentreSharp
import IntervalCertificates.ClockRepairRun

/- Row labels distinguish the fixed zero point, the other point, the
   indexed rows, and the optional last row. Counts omit the final fit scan. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
open Finset Stair
noncomputable section

inductive Row
  | zero
  | other
  | mid (j : ℕ)
  | last
  deriving DecidableEq

open Row

def rows (m : ℕ) : Finset Row :=
  insert zero (insert other (((range (m+1)).filter (fun j => 1 ≤ j)).image mid))

variable {m j i : ℕ}

@[simp] theorem rowZero (m : ℕ) : zero ∈ rows m := by simp [rows]
@[simp] theorem rowOther (m : ℕ) : other ∈ rows m := by simp [rows]
@[simp] theorem rowLast (m : ℕ) : last ∉ rows m := by simp [rows]
@[simp] theorem rowMid : mid j ∈ rows m ↔ 1 ≤ j ∧ j ≤ m := by simp [rows, Nat.lt_succ_iff, and_comm]

theorem powPos (m i : ℕ) : 0 < power m i := by unfold power; positivity

theorem strictPower (d : ℕ) : (d:ℝ)+2 < 3^(d+1) := by
  rw [pow_succ]
  linarith only [powerGap d,Nat.cast_nonneg (α := ℝ) d]

/-- At an integer start, just one member attains the positive envelope. -/
theorem envelope (hi : i ≤ m) (j : ℕ) :
    ((i:ℝ)-j+1)*power m i ≤ power m j ∧
    (((i:ℝ)-j+1)*power m i = power m j → i = j) := by
  rcases lt_trichotomy i j with h | h | h
  · have ij : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have lt := lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (show (i:ℝ)-j+1 ≤ 0 by linarith) (powPos m i).le) (powPos m j)
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩
  · subst i
    simp
  obtain ⟨d,hd⟩ : ∃ d, i = j+(d+1) := ⟨i-j-1,by omega⟩
  have eq : (i:ℝ) = j+((d:ℝ)+1) := by exact_mod_cast hd
  have g : (i:ℝ)-j+1 < 3^(d+1) := by linarith only [eq,strictPower d]
  have e : power m j = 3^(d+1)*power m i := by
    unfold power
    rw [← pow_add,show d+1+(m-i) = m-j by omega]
  have lt := (mul_lt_mul_of_pos_right g (powPos m i)).trans_eq e.symm
  exact ⟨lt.le,fun he => (lt.ne he).elim⟩

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r x t z : ℝ} {p q : I}

/-- Uniqueness includes the clock, even if a scan can break ties arbitrarily. -/
def selects (A : Finset I) (a b s w : I → ℝ) (L r x : ℝ) (p q : I) : Prop :=
  activePair A a b s w L r x p q ∧
  ∀ y u v, activePair A a b s w L r y u v → y = x ∧ u = p ∧ v = q

theorem pin (hp : p ∈ A) (hq : q ∈ A) (lx : L ≤ x)
    (meet : tight (fun i => a i-w i*r) (fun i => b i+w i*r) s p q x)
    (bound : ∀ i ∈ A, ∀ k ∈ A, s i < s k →
      a i-w i*r+s i*x ≤ b k+w k*r+s k*x ∧
      (a i-w i*r+s i*x = b k+w k*r+s k*x → i = p ∧ k = q)) :
    selects A a b s w L r x p q := by
  refine ⟨⟨hp,hq,⟨lx,fun i hi k hk ik => (bound i hi k hk ik).1,
    Or.inr ⟨p,hp,q,hq,meet⟩⟩,meet⟩,?_⟩
  rintro y u v ⟨hu,hv,hy,uv,eq⟩
  have xy : x ≤ y := by
    by_contra! lt
    linarith only [hy.2.1 p hp q hq meet.1,meet.2,
      mul_pos (sub_pos.mpr meet.1) (sub_pos.mpr lt)]
  have yx : y ≤ x := by
    by_contra! lt
    linarith only [(bound u hu v hv uv).1,eq,mul_pos (sub_pos.mpr uv) (sub_pos.mpr lt)]
  obtain rfl := yx.antisymm xy
  exact ⟨rfl,(bound u hu v hv uv).2 eq⟩

/-- A sufficient endpoint test using a separate witness for each ordered pair. -/
theorem edgePass
    (witness : ∀ i ∈ A, ∀ k ∈ A, ∃ x, L ≤ x ∧ x ≤ U ∧ a i+s i*x ≤ b k+s k*x) :
    satisfies (endpoints A a b s w L U) 0 := by
  rintro _ _ ⟨i,hi,k,hk,rfl,rfl⟩
  obtain ⟨y,h₁,h₂,h₃⟩ := witness i hi k hk
  unfold gap edge
  rw [mul_zero]
  split
  · next h => linarith only [h₃,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h₂)]
  next h => linarith only [h₃,mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr h₁)]

/-- One attaining triple and a feasible endpoint suffice for a full slope. -/
theorem finishGroup (lu : L ≤ U) (fit : restored A a b s w L U t)
    (lt : r < t) {v : ℝ}
    (attain : ∃ d h, family A a b s w v d h ∧ 0 < h ∧ d = h*t) :
    batch (family A a b s w v) r t :=
  ⟨lt,fun d h c => (weighted lu).mp fit d h (familyLine c),attain⟩

theorem toPath (A : Finset I) (a b s w : I → ℝ) (L : ℝ)
    (steps : ∀ j : ℕ, 1 ≤ j → j ≤ m → jump A a b s w L ((j:ℝ)-1) j) :
    path A a b s w L m 0 m := by
  suffices h : ∀ n k : ℕ, k+n = m → path A a b s w L n k m by
    simpa using h m 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero => intro k e; change (k:ℝ) = m; simp [← e]
  | succ n ih =>
    intro k e
    change ∃ t, jump A a b s w L k t ∧ path A a b s w L n t m
    refine ⟨↑(k+1:ℕ),?_,ih _ (by omega)⟩
    simpa using steps (k+1) (by omega) (by omega)

theorem toRun (A : Finset I) (a b s w : I → ℝ)
    (steps : ∀ j : ℕ, 1 ≤ j → j ≤ m → step A a b s w ((j:ℝ)-1) j) :
    run A a b s w m 0 m := by
  suffices h : ∀ n k : ℕ, k+n = m → run A a b s w n k m by
    simpa using h m 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero => intro k e; change (k:ℝ) = m; simp [← e]
  | succ n ih =>
    intro k e
    change ∃ t, step A a b s w k t ∧ run A a b s w n t m
    refine ⟨↑(k+1:ℕ),?_,ih _ (by omega)⟩
    simpa using steps (k+1) (by omega) (by omega)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split
