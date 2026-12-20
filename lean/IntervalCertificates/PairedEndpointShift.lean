import IntervalCertificates.PairedEndpointSwitch

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Move the count ratio of each contact row toward the upper row.
   Each resulting cost is a nonnegative combination of old costs. -/

def Admissible (T : Finset ℝ) (s : ℝ → ℝ) :=
  ∀ t ∈ T, 1 ≤ s t ∧ s t < t ∧ t < 2

def moved (D N : Line) (x t r : ℝ) :=
  (2-x) * lowerCost D N t r + (x-1) * upperCost D N r

def Shifted (s : ℝ → ℝ) (c : ℝ) (T : Finset ℝ) (aff : Bool) (l u : ℝ) : Prop :=
  ∃ D N : Line, (aff = true → D.d = 0) ∧ 0 < val D l ∧ 0 < val D u ∧
    Checked (upperCost D N) l u ∧ (∀ t ∈ T, Checked (moved D N (s t) t) l u) ∧
    Checked (fun r => (val N r - c*val D r)*(r-1)) l u

variable {s : ℝ → ℝ} {T : Finset ℝ} {l u t x c : ℝ} {D N : Line} {aff : Bool} {n : ℕ}

theorem interiorRows (ok : Admissible T s) : Interior T :=
  fun t m => ⟨(ok t m).1.trans_lt (ok t m).2.1,(ok t m).2.2⟩

/-- The displayed row with counts x and 1 has exactly this cleared cost. -/
theorem movedRow (D N : Line) (x t r : ℝ) (h : t < 2) :
    moved D N x t r =
      val D r * ((t-x)^2/(2-t)^2 + (x-r)*((2-x)/(2-t)^2)) + val N r*(r-x) := by
  have nz : (2-t)^2 ≠ 0 := (pow_pos (sub_pos.mpr h) 2).ne'
  have e : (2-x) * (((t-1)^2 + 1 - r)/(2-t)^2) + (x-1) =
      (t-x)^2/(2-t)^2 + (x-r)*((2-x)/(2-t)^2) := by
    apply (mul_right_cancel₀ nz)
    rw [add_mul, mul_assoc (2-x), div_mul_cancel₀ _ nz, add_mul,
      div_mul_cancel₀ _ nz, mul_assoc (x-r), div_mul_cancel₀ _ nz]
    ring
  rw [← e]
  unfold moved lowerCost upperCost
  ring

theorem scaledCheck {f : ℝ → ℝ} (a : 0 ≤ x) (h : Checked f l u) :
    Checked (fun r => x*f r) l u := by
  obtain ⟨A,B,C,H,g⟩ := h
  have e (r) : quad (x*A) (x*B) (x*C) r = x*quad A B C r := by unfold quad; ring
  have b : middle (x*A) (x*B) (x*C) l u = x*middle A B C l u := by unfold middle; ring
  refine ⟨x*A,x*B,x*C,⟨?_,?_,?_⟩,fun r => by rw [e,g]⟩
  · rw [e]; exact mul_nonneg a H.1
  · rw [b]; exact mul_nonneg a H.2.1
  rw [e]; exact mul_nonneg a H.2.2

theorem moveCell (ok : Admissible T s) (h : Cell c T aff l u) : Shifted s c T aff l u := by
  obtain ⟨D,N,k,p,q,f,g,h⟩ := h
  refine ⟨D,N,k,p,q,f,?_,h⟩
  intro t m
  obtain ⟨a,b,d⟩ := ok t m
  exact checkedAdd (scaledCheck (sub_nonneg.mpr (b.trans d).le) (g t m))
    (scaledCheck (sub_nonneg.mpr a) f)

theorem movePieces (ok : Admissible T s) (h : Pieces (Cell c T aff) l u n) :
    Pieces (Shifted s c T aff) l u n := by
  induction h with
  | leaf a p => exact .leaf a (moveCell ok p)
  | join _ _ p q => exact .join p q

theorem balance (D N : Line) {t : ℝ} (h : t < 2) (x r : ℝ) :
    (2-r)*moved D N x t r + (r-x)*upperCost D N r =
      (2-x)*(val D r * (r-t)^2 / (2-t)^2) := by
  rw [← contactIdentity D N h r]
  unfold moved
  ring

theorem touch (a : x < t) (b : t < 2)
    (p : 0 ≤ upperCost D N t) (q : 0 ≤ moved D N x t t) :
    upperCost D N t = 0 ∧ moved D N x t t = 0 := by
  have h := balance D N b x t
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,mul_zero] at h
  constructor
  · exact le_antisymm (by
      by_contra! bad
      linarith only [mul_pos (sub_pos.mpr a) bad,mul_nonneg (sub_pos.mpr b).le q,h]) p
  exact le_antisymm (by
    by_contra! bad
    linarith only [mul_pos (sub_pos.mpr b) bad,mul_nonneg (sub_pos.mpr a).le p,h]) q

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
