import IntervalCertificates.ClockEdgePrefix

/- Normalized violations. A fixed middle slope may have many rows.
   Each side can be searched once after choosing the middle row. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Combined

noncomputable section
structure Form where
  height : ℝ
  speed : ℝ
deriving DecidableEq

def eval (f : Form) (x : ℝ) := f.height - f.speed*x

def side (m a : Form) (g : ℝ) : Form :=
  ⟨(m.height+a.height)/g, (m.speed+a.speed)/g⟩

theorem expand (m a : Form) (g x : ℝ) :
    eval (side m a g) x = (eval m x + eval a x)/g := by
  unfold eval side
  dsimp
  rw [div_mul_eq_mul_div, ← sub_div]
  congr 1
  ring

theorem residual (m a b : Form) (g h x : ℝ) (hg : 0 < g) (hh : 0 < h) :
    (eval (side m a g) x + eval (side m b h) x) * (g*h) =
      ((g+h)*m.height + h*a.height + g*b.height) -
        ((g+h)*m.speed + h*a.speed + g*b.speed)*x := by
  rw [expand, expand, add_mul, ← mul_assoc, mul_comm g h,
      ← mul_assoc, div_mul_cancel₀ _ hh.ne', div_mul_cancel₀ _ hg.ne']
  unfold eval
  ring

/-- No joint maximization over triples is necessary. -/
theorem select (m a b n c d : Form) (g h u v x : ℝ)
    (hu : 0 < u) (hv : 0 < v) (middle : eval n x ≤ eval m x)
    (left : eval (side m c u) x ≤ eval (side m a g) x)
    (right : eval (side m d v) x ≤ eval (side m b h) x) :
    eval (side n c u) x + eval (side n d v) x ≤
    eval (side m a g) x + eval (side m b h) x := by
  refine le_trans ?_ (add_le_add left right)
  simp only [expand]
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add_right middle _) hu.le)
    (div_le_div_of_nonneg_right (add_le_add_right middle _) hv.le)

theorem slopeDrop {f g : Form} {x y : ℝ} (xy : x < y)
    (early : eval g x ≤ eval f x) (late : eval f y ≤ eval g y) :
    g.speed ≤ f.speed := by
  unfold eval at *
  by_contra! h
  linarith only [early,late,mul_pos (sub_pos.mpr h) (sub_pos.mpr xy)]

theorem unchanged {f g : Form} {x y : ℝ}
    (early : eval g x ≤ eval f x) (late : eval f y ≤ eval g y)
    (eq : g.speed = f.speed) : f = g := by
  cases f
  cases g
  simp only [eval] at early late eq
  rw [eq] at early late
  simp only [Form.mk.injEq]
  exact ⟨by linarith,eq.symm⟩

/-- A later violated line must lose speed on one side if its middle
    form has not changed and the old line has already been paid for. -/
theorem strictSide {a b c d : Form} {x y : ℝ} (xy : x < y)
    (le₁ : eval c x ≤ eval a x) (le₂ : eval d x ≤ eval b x)
    (ge₁ : eval a y ≤ eval c y) (ge₂ : eval b y ≤ eval d y)
    (old : eval a y + eval b y ≤ 0) (new : 0 < eval c y + eval d y) :
    c.speed ≤ a.speed ∧ d.speed ≤ b.speed ∧ (c.speed < a.speed ∨ d.speed < b.speed) := by
  have h := slopeDrop xy le₁ ge₁
  have k := slopeDrop xy le₂ ge₂
  refine ⟨h,k,?_⟩
  by_contra! fail
  rw [unchanged le₁ ge₁ (h.antisymm fail.1), unchanged le₂ ge₂ (k.antisymm fail.2)] at old
  exact (not_lt.mpr old) new

/-- When two batches give necessary lower bounds, settling both is safe. -/
theorem unionStep {p g : ℝ} (S : Set ℝ)
    (pair : ∀ r ∈ S, p ≤ r) (group : ∀ r ∈ S, g ≤ r)
    (P G : ℝ → Prop) (hp : ∀ u, p ≤ u → P u) (hg : ∀ u, g ≤ u → G u) :
    (∀ r ∈ S, max p g ≤ r) ∧ P (max p g) ∧ G (max p g) :=
  ⟨fun r hr => max_le (pair r hr) (group r hr), hp _ (le_max_left _ _),
   hg _ (le_max_right _ _)⟩

/- Rank by the number of strictly slower entries. Repetitions are allowed. -/
open Finset
variable {I : Type} {A : Finset I} {f : I → Form} {i j : I}

def rank (A : Finset I) (f : I → Form) (i : I) :=
  (A.filter fun k => (f k).speed < (f i).speed).card

theorem rankBound (hi : i ∈ A) : rank A f i < A.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun sub => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (sub hi)).2

theorem rankWeak (h : (f i).speed ≤ (f j).speed) :
    rank A f i ≤ rank A f j := by
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_of_lt_of_le (mem_filter.mp hk).2 h⟩

theorem rankStrong (hi : i ∈ A) (h : (f i).speed < (f j).speed) :
    rank A f i < rank A f j := by
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_trans (mem_filter.mp hk).2 h⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,h⟩))).2

/-- The combined rank of a selected triple. Left and right side families
    depend on the middle form, so their ranks may reset on a middle change. -/
def index (M L R : Finset I) (m : I → Form) (a b : Form → I → Form) (i j k : I) :=
  rank M m j * (L.card + R.card - 1) +
    (rank L (a (m j)) i + rank R (b (m j)) k)

theorem span {p q u v N : ℕ} (drop : p < q) (small : u < N) :
    p*N + u < q*N + v := by
  have z := Nat.mul_le_mul_right N drop
  rw [Nat.succ_mul] at z
  omega

theorem indexBound {M L R : Finset I} {m : I → Form} {a b : Form → I → Form}
    {k : I} (hi : i ∈ L) (hj : j ∈ M) (hk : k ∈ R) :
    index M L R m a b i j k < M.card * (L.card + R.card - 1) := by
  unfold index
  apply span (v := 0) (rankBound hj)
  have l := rankBound (f := a (m j)) hi
  have r := rankBound (f := b (m j)) hk
  omega

/-- Each subsequent positive violation of one orientation has a strictly
    smaller index. The hypotheses compare only the two chosen triples. -/
theorem decrease {M L R : Finset I} (m : I → Form) (a b : Form → I → Form)
    {i j k u v w : I} (hu : u ∈ L) (hv : v ∈ M) (hw : w ∈ R)
    {x y : ℝ} (xy : x < y)
    (em : eval (m v) x ≤ eval (m j) x)
    (lm : eval (m j) y ≤ eval (m v) y)
    (el : eval (a (m j) u) x ≤ eval (a (m j) i) x)
    (er : eval (b (m j) w) x ≤ eval (b (m j) k) x)
    (ll : eval (a (m v) i) y ≤ eval (a (m v) u) y)
    (lr : eval (b (m v) k) y ≤ eval (b (m v) w) y)
    (old : eval (a (m j) i) y + eval (b (m j) k) y ≤ 0)
    (new : 0 < eval (a (m v) u) y + eval (b (m v) w) y) :
    index M L R m a b u v w < index M L R m a b i j k := by
  unfold index
  rcases (slopeDrop xy em lm).lt_or_eq with h|h
  · apply span (rankStrong hv h)
    have l := rankBound (f := a (m v)) hu
    have r := rankBound (f := b (m v)) hw
    omega
  have eq := unchanged em lm h
  rw [eq] at el er old
  have r : rank M m v = rank M m j := le_antisymm (rankWeak h.le) (rankWeak h.ge)
  rw [eq,r]
  have z := strictSide xy el er ll lr old new
  apply Nat.add_lt_add_left
  rcases z.2.2 with win|win
  · exact Nat.add_lt_add_of_lt_of_le (rankStrong hu win) (rankWeak z.2.1)
  · exact Nat.add_lt_add_of_le_of_lt (rankWeak z.1) (rankStrong hw win)

/-- Apply the index bound and strict decrease to a list of successive
    positive selections represented by a function on the first n indices. -/
theorem count {N n : ℕ} (score : ℕ → ℕ)
    (bound : ∀ i, i < n → score i < N)
    (drop : ∀ i, i+1 < n → score (i+1) < score i) :
    n ≤ N := by
  have aux : ∀ i, i < n → i + score i < N := by
    intro i
    induction i with
    | zero => intro h; simpa only [zero_add] using bound 0 h
    | succ i ih =>
      intro h
      have p := ih (by omega)
      have q := drop i h
      omega
  by_cases h : n = 0
  · omega
  have p := aux (n-1) (by omega)
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Combined
