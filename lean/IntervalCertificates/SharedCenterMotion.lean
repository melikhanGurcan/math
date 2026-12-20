import IntervalCertificates.SharedCenterRows

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
open Finset
noncomputable section

variable {Y J : Type} [DecidableEq Y] [DecidableEq J]
abbrev Cell (Y J : Type) := Y × J
abbrev Loc (Y J : Type) := Option Y × J

/-- A cell uses either its own position or the shared position in its column. -/
def site (r : Finset (Cell Y J)) (z : Cell Y J) : Loc Y J :=
  (if z ∈ r then none else some z.1, z.2)

def visible (s r : Finset (Cell Y J)) (T : Finset (Loc Y J)) :=
  s.filter fun z => site r z ∈ T

def score (s r : Finset (Cell Y J)) (v : Cell Y J → ℕ) (T : Finset (Loc Y J)) :=
  ∑ z ∈ visible s r T, v z

def domain (a : Finset Y) (b : Finset J) :=
  (insert none (a.image some)) ×ˢ b

def choices (a : Finset Y) (b : Finset J) :=
  (domain a b).powerset.filter fun T => T.card ≤ b.card

def best (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J)) (v : Cell Y J → ℕ) :=
  (choices a b).sup (score (a ×ˢ b) r v)

def legal (b : Finset J) (w v : Cell Y J → ℕ) :=
  (∀ y, total b v y = total b w y) ∧ (∀ z, 0 < w z → 0 < v z)

variable {a : Finset Y} {b : Finset J} {r s : Finset (Cell Y J)}
    {w v : Cell Y J → ℕ} {x y : Cell Y J} {d : ℕ}

theorem compareBest (a : Finset Y) (b : Finset J)
    (h : ∀ T, score (a ×ˢ b) s v T ≤ score (a ×ˢ b) r w T + 1) :
    best a b s v ≤ best a b r w + 1 := by
  apply Finset.sup_le
  intro T hT
  exact (h T).trans (Nat.add_le_add_right
    (le_sup (f := score (a ×ˢ b) r w) hT) _)

/-- Moving d arrivals between two cells. -/
def transfer (w : Cell Y J → ℕ) (x y : Cell Y J) (d : ℕ) (z : Cell Y J) :=
  w z - (if z = x then d else 0) + (if z = y then d else 0)

theorem shifted (s : Finset (Cell Y J)) (h : d ≤ w x) :
    (∑ z ∈ s, transfer w x y d z) + (if x ∈ s then d else 0) =
      (∑ z ∈ s, w z) + (if y ∈ s then d else 0) := by
  have E : ∀ z, transfer w x y d z + (if z = x then d else 0) =
      w z + (if z = y then d else 0) := by
    intro z
    by_cases hx : z = x
    · subst z
      simp [transfer]
      omega
    simp [transfer,hx]
  have H := sum_congr (s₁ := s) rfl (fun z _ => E z)
  simpa [sum_add_distrib] using H

theorem preserves (hx : x.2 ∈ b) (hy : y.2 ∈ b) (same : x.1 = y.1)
    (h : d ≤ w x - 1) : legal b w (transfer w x y d) := by
  constructor
  · intro k
    have e := shifted (y := y) ({k} ×ˢ b) (h.trans (Nat.sub_le ..))
    simp only [mem_product,mem_singleton,hx,hy,same,and_true,add_left_inj] at e
    simpa [total] using e
  intro z hi
  by_cases eq : z = x
  · subst z
    simp [transfer]
    omega
  simp [transfer,eq]
  omega

theorem transferSteps (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J))
    (y : Cell Y J) (h : d+1 ≤ w x) :
    best a b r (transfer w x y (d+1)) ≤ best a b r (transfer w x y d) + 1 ∧
    best a b r (transfer w x y d) ≤ best a b r (transfer w x y (d+1)) + 1 := by
  constructor <;> apply compareBest <;> intro T <;>
    have e := shifted (y := y) (visible (a ×ˢ b) r T) h <;>
    have f := shifted (y := y) (visible (a ×ˢ b) r T) ((Nat.le_succ d).trans h) <;>
    unfold score <;> split_ifs at e f <;> omega

theorem singleStep (a : Finset Y) (b : Finset J) (r : Finset (Cell Y J))
    (h : w x ≤ 1) :
    best a b (insert x r) w ≤ best a b r w + 1 := by
  apply compareBest
  intro T
  have sub : visible (a ×ˢ b) (insert x r) T ⊆ insert x (visible (a ×ˢ b) r T) := by
    intro z hz
    by_cases hx : z = x
    · exact mem_insert.mpr (.inl hx)
    exact mem_insert.mpr (.inr (by simpa [visible,site,hx] using hz))
  have e := sum_le_sum_of_subset (f := w) sub
  unfold score
  by_cases hh : x ∈ visible (a ×ˢ b) r T
  · rw [insert_eq_of_mem hh] at e
    exact e.trans (Nat.le_succ _)
  rw [sum_insert hh] at e
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
