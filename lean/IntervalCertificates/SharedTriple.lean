import IntervalCertificates.SharedMixClock
import Mathlib.Data.Finset.Prod

/- A single adjustable clock. Each index has a lower and upper intercept
   and one slope. The intercepts need not share a width. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine

open Finset
variable {I : Type} {A : Finset I} {a b s : I → ℝ} {L U x : ℝ} {p q : I}

def hit (a b s : I → ℝ) (i : I) (c z : ℝ) : Prop :=
  a i + s i * c ≤ z ∧ z ≤ b i + s i * c

def feasible (A : Finset I) (a b s : I → ℝ) (L U : ℝ) : Prop :=
  ∃ c z : ℝ, L ≤ c ∧ c ≤ U ∧ ∀ i ∈ A, hit a b s i c z

def pairs (A : Finset I) (a b s : I → ℝ) (L U : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∃ c z : ℝ, L ≤ c ∧ c ≤ U ∧ hit a b s i c z ∧ hit a b s j c z

def three (a b s : I → ℝ) (L U : ℝ) (p q i : I) : Prop :=
  ∃ c z : ℝ, L ≤ c ∧ c ≤ U ∧
    hit a b s p c z ∧ hit a b s q c z ∧ hit a b s i c z

/-- A tight ordered pair fixes the centre at x and forces the clock to be
    at least x in any solution containing this pair. -/
def tight (a b s : I → ℝ) (p q : I) (x : ℝ) : Prop :=
  s p < s q ∧ a p + s p * x = b q + s q * x

/-- The earliest clock satisfying only the lower bounds, before checking U. -/
def first (A : Finset I) (a b s : I → ℝ) (L x : ℝ) : Prop :=
  L ≤ x ∧
  (∀ i ∈ A, ∀ j ∈ A, s i < s j → a i + s i*x ≤ b j + s j*x) ∧
  (x = L ∨ ∃ p ∈ A, ∃ q ∈ A, tight a b s p q x)

theorem firstExists (A : Finset I) (a b s : I → ℝ) (L : ℝ) :
    ∃ x, first A a b s L x := by
  classical
  let T := (A ×ˢ A).filter fun e => s e.1 < s e.2
  let f : I × I → ℝ := fun e => (a e.1 - b e.2) / (s e.2 - s e.1)
  let C := insert L (T.image f)
  obtain ⟨x,hx,top⟩ := exists_max_image C id ⟨L,mem_insert_self _ _⟩
  change ∀ y ∈ C, y ≤ x at top
  refine ⟨x,top L (mem_insert_self _ _),?_,?_⟩
  · intro i hi j hj h
    have row : (i,j) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h⟩
    have le : (a i - b j) / (s j - s i) ≤ x :=
      top (f (i,j)) (mem_insert_of_mem (mem_image_of_mem f row))
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp le]
  rcases mem_insert.mp hx with h | h
  · exact Or.inl h
  obtain ⟨⟨i,j⟩,hij,eq⟩ := mem_image.mp h
  obtain ⟨r,g⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp r
  change s i < s j at g
  change (a i - b j) / (s j - s i) = x at eq
  exact Or.inr ⟨i,hi,j,hj,g,by linarith only [(div_eq_iff (sub_pos.mpr g).ne').mp eq]⟩

theorem forced {c z : ℝ} (t : tight a b s p q x)
    (hp : hit a b s p c z) (hq : hit a b s q c z) : x ≤ c := by
  by_contra! h
  linarith only [t.2,hp.1,hq.2,mul_pos (sub_pos.mpr t.1) (sub_pos.mpr h)]

theorem firstNecessary {c z : ℝ} (f : first A a b s L x) (cl : L ≤ c)
    (h : ∀ i ∈ A, hit a b s i c z) : x ≤ c := by
  rcases f.2.2 with he | ⟨i,hi,j,hj,t⟩
  · exact he ▸ cl
  exact forced t (h i hi) (h j hj)

theorem firstInRange (f : first A a b s L x) (lu : L ≤ U)
    (h : pairs A a b s L U) : x ≤ U := by
  rcases f.2.2 with he | ⟨i,hi,j,hj,t⟩
  · exact he ▸ lu
  obtain ⟨c,z,_,cu,r,w⟩ := h i hi j hj
  exact (forced t r w).trans cu

/-- Every nondecreasing gap can only become easier at an earlier clock. -/
theorem earlier {i j : I} {c z : ℝ} (ij : s j ≤ s i) (xc : x ≤ c)
    (u : hit a b s i c z) (v : hit a b s j c z) :
    a i + s i*x ≤ b j + s j*x := by
  linarith only [u.1,v.2,mul_nonneg (sub_nonneg.mpr ij) (sub_nonneg.mpr xc)]

theorem atLeft (f : first A a b s L L) (h : pairs A a b s L U) :
    ∃ z, ∀ i ∈ A, hit a b s i L z := by
  apply common (l := fun i => a i + s i*L) (r := fun i => b i + s i*L)
  intro i hi j hj
  rcases lt_or_ge (s i) (s j) with ij | ij
  · exact f.2.1 i hi j hj ij
  obtain ⟨c,z,l,_,u,v⟩ := h i hi j hj
  exact earlier ij l u v

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine
