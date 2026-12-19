import IntervalCertificates.Collision

/-! The seven-block word 2066205 has a triangular set of normalized
certificates. The three free entries are the weights of A₃, B₃ and A₇. -/
namespace IntervalCertificates.Pentagons.Gap
noncomputable section
open Finset

def slopes : Fin 7 → ℝ := ![-1/2,-2,2,2,-1/2,-2,1]

/-- A strictly negative slope followed by one below −1 forces both
extra weights to vanish. The pair in the middle splits the mass equally. -/
theorem barrier {p q a b c d f g e h : ℝ} (hp : p < 0) (hq : q < -1)
    (hb : 0 ≤ b) (hf : 0 ≤ f) (he : 0 ≤ e) (hh : 0 ≤ h)
    (s : LinkAt p a b c d e) (t : LinkAt q c d f g h) :
    b = 0 ∧ f = 0 ∧ e = 0 ∧ h = 0 ∧ c = a/2 ∧ d = a/2 ∧ g = a := by
  have l := mul_nonpos_of_nonpos_of_nonneg hp.le he
  have r := mul_nonpos_of_nonpos_of_nonneg (show 1+q ≤ 0 by linarith) hh
  have eq : 2*b + 2*f = p*e + (1+q)*h := by linarith only [s.2,t.1,t.2]
  have be : b = 0 := by linarith
  have fe : f = 0 := by linarith
  have ee : e = 0 :=
    (mul_eq_zero.mp (show p * e = 0 by linarith)).resolve_left hp.ne
  have ze : h = 0 := (mul_eq_zero.mp (show (1+q) * h = 0 by linarith)).resolve_left
    (show 1+q ≠ 0 by linarith)
  rw [be,ee] at s
  rw [fe,ze] at t
  refine ⟨be,fe,ee,ze,?_,?_,?_⟩ <;> linarith only [s.1,s.2,t.1]

/-- The coordinates are actual weights, without a change of scale. -/
def profile (x y z : ℝ) : Weights 7 :=
  Sum.elim ![(x+3*y)/4,(x+3*y)/8,0,x,2*x+4*y,x+2*y,0,z]
    (Sum.elim ![0,(x+3*y)/8,(x+3*y)/4,y,0,x+2*y,2*x+4*y,3*x+6*y]
      ![0,0,(3*x+y)/4,x+3*y,0,0,x+2*y+z])

theorem profileSum (x y z : ℝ) :
    (∑ r, profile x y z r) = (27*x+53*y+4*z)/2 := by
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, profile, Sum.elim]
  ring

theorem profileBalanced (x y z : ℝ) : BalancedAt slopes (profile x y z) := by
  intro i
  fin_cases i
  · change LinkAt (-1/2) ((x+3*y)/4) (0) ((x+3*y)/8) ((x+3*y)/8) (0)
    constructor <;> ring
  · change LinkAt (-2) ((x+3*y)/8) ((x+3*y)/8) (0) ((x+3*y)/4) (0)
    constructor <;> ring
  · change LinkAt (2) (0) ((x+3*y)/4) (x) (y) ((3*x+y)/4)
    constructor <;> ring
  · change LinkAt (2) (x) (y) (2*x+4*y) (0) (x+3*y)
    constructor <;> ring
  · change LinkAt (-1/2) (2*x+4*y) (0) (x+2*y) (x+2*y) (0)
    constructor <;> ring
  · change LinkAt (-2) (x+2*y) (x+2*y) (0) (2*x+4*y) (0)
    constructor <;> ring
  · change LinkAt (1) (0) (2*x+4*y) (z) (3*x+6*y) (x+2*y+z)
    constructor <;> ring

theorem profileNonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∀ r, 0 ≤ profile x y z r := by
  rintro (i|i|i)
  all_goals fin_cases i <;> norm_num [profile,Sum.elim] <;> linarith

theorem profileNormal {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 27*x+53*y+4*z = 2) : NormalAt slopes (profile x y z) := by
  refine ⟨profileNonneg hx hy hz,profileBalanced _ _ _,?_⟩
  rw [profileSum,hs]
  norm_num

theorem profileUnique {u : Weights 7} (h : NormalAt slopes u) :
    u = profile (u (A 3)) (u (B 3)) (u (A 7)) := by
  have l0 : LinkAt (-1/2) (u (A 0)) (u (B 0)) (u (A 1)) (u (B 1)) (u (E 0)) := h.2.1 0
  have l1 : LinkAt (-2) (u (A 1)) (u (B 1)) (u (A 2)) (u (B 2)) (u (E 1)) := h.2.1 1
  have l2 : LinkAt (2) (u (A 2)) (u (B 2)) (u (A 3)) (u (B 3)) (u (E 2)) := h.2.1 2
  have l3 : LinkAt (2) (u (A 3)) (u (B 3)) (u (A 4)) (u (B 4)) (u (E 3)) := h.2.1 3
  have l4 : LinkAt (-1/2) (u (A 4)) (u (B 4)) (u (A 5)) (u (B 5)) (u (E 4)) := h.2.1 4
  have l5 : LinkAt (-2) (u (A 5)) (u (B 5)) (u (A 6)) (u (B 6)) (u (E 5)) := h.2.1 5
  have l6 : LinkAt (1) (u (A 6)) (u (B 6)) (u (A 7)) (u (B 7)) (u (E 6)) := h.2.1 6
  obtain ⟨b0,a2,e0,e1,a1,b1,b2⟩ :=
    barrier (by norm_num) (by norm_num) (h.1 _) (h.1 _) (h.1 _) (h.1 _) l0 l1
  obtain ⟨b4,a6,e4,e5,a5,b5,b6⟩ :=
    barrier (by norm_num) (by norm_num) (h.1 _) (h.1 _) (h.1 _) (h.1 _) l4 l5
  let x := u (A 3)
  let y := u (B 3)
  let z := u (A 7)
  have a0 : u (A 0) = (x+3*y)/4 := by
    dsimp [x,y]
    linarith only [a2,b2,l2.1,l2.2]
  have a4 : u (A 4) = 2*x+4*y := by
    dsimp [x,y]
    linarith only [b4,l3.1,l3.2]
  funext r
  rcases r with i|i|i
  · fin_cases i
    · change u (A 0) = ((x+3*y)/4)
      exact a0
    · change u (A 1) = ((x+3*y)/8)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a0,a1]
    · change u (A 2) = (0)
      exact a2
    · change u (A 3) = (x)
      rfl
    · change u (A 4) = (2*x+4*y)
      exact a4
    · change u (A 5) = (x+2*y)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,a5]
    · change u (A 6) = (0)
      exact a6
    · change u (A 7) = (z)
      rfl
  · fin_cases i
    · change u (B 0) = (0)
      exact b0
    · change u (B 1) = ((x+3*y)/8)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a0,b1]
    · change u (B 2) = ((x+3*y)/4)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a0,b2]
    · change u (B 3) = (y)
      rfl
    · change u (B 4) = (0)
      exact b4
    · change u (B 5) = (x+2*y)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,b5]
    · change u (B 6) = (2*x+4*y)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,b6]
    · change u (B 7) = (3*x+6*y)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,a6,b6,l6.1,l6.2]
  · fin_cases i
    · change u (E 0) = (0)
      exact e0
    · change u (E 1) = (0)
      exact e1
    · change u (E 2) = ((3*x+y)/4)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a0,b2,a2,l2.1]
    · change u (E 3) = (x+3*y)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,b4,l3.1]
    · change u (E 4) = (0)
      exact e4
    · change u (E 5) = (0)
      exact e5
    · change u (E 6) = (x+2*y+z)
      dsimp [x,y,z] at a0 a4 ⊢
      linarith only [a4,a6,b6,l6.1,l6.2]

theorem triangle (u : Weights 7) :
    NormalAt slopes u ↔ ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      27*x+53*y+4*z = 2 ∧ u = profile x y z := by
  constructor
  · intro h
    have s := h.2.2
    rw [profileUnique h,profileSum] at s
    exact ⟨_,_,_,h.1 _,h.1 _,h.1 _,by linarith only [s],profileUnique h⟩
  · rintro ⟨_,_,_,hx,hy,hz,hs,rfl⟩
    exact profileNormal hx hy hz hs
end
end IntervalCertificates.Pentagons.Gap
