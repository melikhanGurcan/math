import Mathlib.Data.Countable.Basic
import IntervalCertificates.SharedCenterGeometry

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
open Finset
noncomputable section

variable {Y : Type}

def distribute (W : Y → ℕ) (h : ℕ) (z : Cell Y ℕ) :=
  W z.1 / h + if z.2 < W z.1 % h then 1 else 0

theorem rowSize (W : Y → ℕ) {h : ℕ} (pos : 0 < h) (y : Y) :
    total (range h) (distribute W h) y = W y := by
  have f : (range h).filter (fun i => i < W y % h) = range (W y % h) := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun l => ⟨l.trans (Nat.mod_lt _ pos),l⟩⟩
  simp only [total,distribute,sum_add_distrib,← sum_filter,f,
    sum_const_nat (m := W y / h) (fun _ _ => rfl),
    sum_const_nat (m := 1) (fun _ _ => rfl),card_range,Nat.mul_one]
  exact Nat.div_add_mod _ _

theorem shape (W : Y → ℕ) (h k : ℕ) (a : Finset Y)
    (cap : ∀ i ∈ a, W i / h ≤ k) :
    Balanced a (range h) (distribute W h) k := by
  intro i hi
  have hi' := cap i hi
  rcases lt_or_eq_of_le hi' with l|l
  · left
    intro j _
    simp only [distribute]
    split <;> omega
  right
  intro j _
  simp only [distribute]
  split <;> omega

theorem locations [Countable Y] {R : ℝ} (nonneg : 0 ≤ R) :
    ∃ x : Label Y ℕ → ℝ, apart x R := by
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Label Y ℕ)
  let x : Label Y ℕ → ℝ := fun i => (f i : ℝ) * (2 * R + 1)
  have grow (i j : Label Y ℕ) (lt : f i < f j) : x i + 2 * R < x j := by
    have inc : (f i : ℝ) + 1 ≤ (f j : ℝ) := by exact_mod_cast lt
    have m := mul_le_mul_of_nonneg_right inc (show 0 ≤ 2*R+1 by linarith)
    unfold x
    linarith
  refine ⟨x,?_⟩
  intro i j c hi hj
  obtain ⟨a,b⟩ := abs_le.mp hi
  obtain ⟨d,e⟩ := abs_le.mp hj
  rcases lt_trichotomy (f i) (f j) with l|l|l
  · linarith [grow i j l]
  · exact inj l
  linarith [grow j i l]

/-- Real placements realizing each intermediate score, for any number
    of zero radii. The coverage W and the private losses D specify
    records of size W + D. A positive D requires at least h main hits. -/
theorem allScores [DecidableEq Y] [Countable Y] {a : Finset Y} {W D : Y → ℕ} {h k m : ℕ}
    {ε : Y → ℝ} {R : ℝ} (hR : 0 ≤ R) (width : ∀ i, 0 ≤ ε i ∧ ε i ≤ R)
    (two : 2 ≤ h) (enough : ∀ i ∈ a, 0 < D i → h ≤ W i)
    (cap : ∀ i ∈ a, W i / h ≤ k)
    (lo : h*k + min h (∑ i ∈ a, (W i - h*k)) ≤ m)
    (hi : m ≤ ∑ i ∈ a, W i) :
    ∃ (x : Label Y ℕ → ℝ) (r : Finset (Cell Y ℕ)) (v : Cell Y ℕ → ℕ),
      apart x R ∧ optimum x D ε a (range h) r v m ∧
        ∀ i ∈ a, total (range h) v i = W i ∧ optimum x D ε {i} (range h) r v (W i) := by
  have pos : 0 < h := by omega
  obtain ⟨x,sep⟩ := locations (Y := Y) hR
  obtain ⟨r,v,f,g⟩ := filled (m := m) (by simpa) (shape W h k a cap)
    (by simpa only [card_range,excess,rowSize W pos])
    (by simpa only [rowSize W pos])
  have nz (i : Y) (u : i ∈ a) (d : 0 < D i) (j : ℕ) (_ : j ∈ range h) : 0 < v (i,j) := by
    apply f.2
    have e : 0 < W i / h := Nat.div_pos (enough i u d) pos
    exact Nat.add_pos_left e _
  refine ⟨x,r,v,sep,?_,?_⟩
  · rw [← g]
    exact exactGeometry sep width nz
  intro i hi'
  have eq := (f.1 i).trans (rowSize W pos i)
  refine ⟨eq,?_⟩
  have nz' : ∀ p ∈ ({i} : Finset Y), 0 < D p → ∀ j ∈ range h, 0 < v (p,j) := by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact nz _ hi'
  simpa only [oneRow,eq] using exactGeometry (r := r) sep width nz'

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
