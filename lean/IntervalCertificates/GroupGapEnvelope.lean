import IntervalCertificates.GroupWeightSmall
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- A strict floor is bracketed by two exact floors at a common price.
   The construction works for any finite nonempty list of options. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {F : Finset α} {n : α → ℕ} {c : α → ℝ}
  {j : ℕ} {a : ℝ} {X Y : α}

def reduced (n : α → ℕ) (c : α → ℝ) (a : ℝ) (L : α) := c L - a * n L

def Best (F : Finset α) (n : α → ℕ) (c : α → ℝ) (a : ℝ) (X : α) : Prop :=
  X ∈ F ∧ ∀ L ∈ F, reduced n c a X ≤ reduced n c a L

/-- The floor is feasible. At every nonnegative price some relaxed
    competitor strictly undercuts every feasible cost. -/
def StrictFloor (F : Finset α) (n : α → ℕ) (c : α → ℝ) (j : ℕ) : Prop :=
  (∃ L ∈ F, j ≤ n L) ∧
  ∀ a : ℝ, 0 ≤ a → ∃ Y ∈ F, ∀ L ∈ F, j ≤ n L →
    reduced n c a Y + a * j < c L

theorem best_exact (opt : Best F n c a X) (ha : 0 ≤ a) :
    ¬ StrictFloor F n c (n X) := by
  intro gap
  obtain ⟨Y,h,under⟩ := gap.2 a ha
  have lt := under X opt.1 le_rfl
  have le := opt.2 Y h
  unfold reduced at lt le
  linarith

def slope (n : α → ℕ) (c : α → ℝ) (Y X : α) : ℝ :=
  (c Y - c X) / ((n Y : ℝ) - n X)

theorem slope_le (lo : n X < n Y) :
    slope n c Y X ≤ a ↔ reduced n c a Y ≤ reduced n c a X := by
  have pos : (0 : ℝ) < (n Y : ℝ) - n X := sub_pos.mpr (Nat.cast_lt.mpr lo)
  unfold slope reduced
  rw [div_le_iff₀ pos]
  constructor <;> intro h <;> linarith

theorem le_slope (lo : n X < n Y) :
    a ≤ slope n c Y X ↔ reduced n c a X ≤ reduced n c a Y := by
  have pos : (0 : ℝ) < (n Y : ℝ) - n X := sub_pos.mpr (Nat.cast_lt.mpr lo)
  unfold slope reduced
  rw [le_div_iff₀ pos]
  constructor <;> intro h <;> linarith

theorem priceCross (gap : StrictFloor F n c j) :
    ∃ a : ℝ, 0 < a ∧ (∃ X, Best F n c a X ∧ n X < j) ∧
      (∃ Y, Best F n c a Y ∧ j ≤ n Y) := by
  obtain ⟨W,wh,wl⟩ := gap.2 0 le_rfl
  have cheap (Y) (hy : Y ∈ F) (ly : j ≤ n Y) : c W < c Y := by
    simpa [reduced] using wl Y hy ly
  have below : n W < j := lt_of_not_ge fun h => (lt_irrefl _) (cheap W wh h)
  let A := F.filter fun L => n L < j
  let B := F.filter fun L => j ≤ n L
  have hw : W ∈ A := mem_filter.mpr ⟨wh,below⟩
  have bn : B.Nonempty := by
    obtain ⟨L,h,q⟩ := gap.1
    exact ⟨L,mem_filter.mpr ⟨h,q⟩⟩
  have choose (Y : α) := exists_max_image A (slope n c Y) ⟨W,hw⟩
  let pick := fun Y => (choose Y).choose
  have inside (Y : α) : pick Y ∈ F ∧ n (pick Y) < j :=
    mem_filter.mp (choose Y).choose_spec.1
  obtain ⟨Y,hy,minimal⟩ := exists_min_image B (fun L => slope n c L (pick L)) bn
  have y := mem_filter.mp hy
  let a := slope n c Y (pick Y)
  have pos : 0 < a :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr (cheap Y y.1 y.2))
      (sub_pos.mpr (Nat.cast_lt.mpr (below.trans_le y.2))))
      ((choose Y).choose_spec.2 W hw)
  have small (L) (h : L ∈ F) (l : n L < j) :
      reduced n c a Y ≤ reduced n c a L :=
    (slope_le (l.trans_le y.2)).mp ((choose Y).choose_spec.2 L (mem_filter.mpr ⟨h,l⟩))
  have large (L) (h : L ∈ F) (l : j ≤ n L) :
      reduced n c a Y ≤ reduced n c a L :=
    (small (pick L) (inside L).1 (inside L).2).trans
      ((le_slope ((inside L).2.trans_le l)).mp (minimal L (mem_filter.mpr ⟨h,l⟩)))
  have opt : Best F n c a Y := by
    refine ⟨y.1,fun L h => ?_⟩
    rcases lt_or_ge (n L) j with l | l
    · exact small L h l
    · exact large L h l
  have tie : reduced n c a (pick Y) ≤ reduced n c a Y :=
    (le_slope ((inside Y).2.trans_le y.2)).mp le_rfl
  exact ⟨a,pos,⟨pick Y,⟨(inside Y).1,fun L h => tie.trans (opt.2 L h)⟩,(inside Y).2⟩,
    ⟨Y,opt,y.2⟩⟩

theorem adjacent (gap : StrictFloor F n c j) :
    ∃ a : ℝ, 0 < a ∧ ∃ X Y, Best F n c a X ∧ Best F n c a Y ∧
      n X < j ∧ j < n Y ∧
      ∀ Z, Best F n c a Z → n X < n Z → n Y ≤ n Z := by
  obtain ⟨a,p,⟨W,o,l⟩,T,u,g⟩ := priceCross gap
  let low := F.filter fun L => Best F n c a L ∧ n L < j
  let high := F.filter fun L => Best F n c a L ∧ j ≤ n L
  obtain ⟨X,x,maximal⟩ := exists_max_image low n ⟨W,mem_filter.mpr ⟨o.1,o,l⟩⟩
  obtain ⟨Y,y,minimal⟩ := exists_min_image high n ⟨T,mem_filter.mpr ⟨u.1,u,g⟩⟩
  obtain ⟨ox,lx⟩ := (mem_filter.mp x).2
  obtain ⟨oy,ly⟩ := (mem_filter.mp y).2
  have lt : j < n Y :=
    lt_of_le_of_ne ly fun e => best_exact oy p.le (e ▸ gap)
  refine ⟨a,p,X,Y,ox,oy,lx,lt,fun Z z h => ?_⟩
  rcases lt_or_ge (n Z) j with t | t
  · exact (not_lt_of_ge (maximal Z (mem_filter.mpr ⟨z.1,z,t⟩)) h).elim
  exact minimal Z (mem_filter.mpr ⟨z.1,z,t⟩)

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
