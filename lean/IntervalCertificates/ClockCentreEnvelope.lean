import IntervalCertificates.ClockCentre

/- The normalized left and right contributions have the same form
   in both orientations. The lists need not be sorted by their rates. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre

open Finset
noncomputable section

variable {I : Type} {a b s w : I → ℝ} {i j k : I} {r : ℝ}

def term (u v d r : ℝ) : ℝ := u/d - (v/d)*r

theorem termValue (u v d r : ℝ) : term u v d r = (u-v*r)/d := by
  unfold term
  rw [div_mul_eq_mul_div,sub_div]

theorem upperSplit (ij : s i < s j) (jk : s j < s k) :
    upper a b s i j k ≤ rate s w i j k * r ↔
    term (a j-b i) (w i+w j) (s j-s i) r +
    term (a j-b k) (w k+w j) (s k-s j) r ≤ 0 := by
  have p := sub_pos.mpr ij
  have q := sub_pos.mpr jk
  rw [termValue,termValue,div_add_div _ _ p.ne' q.ne',div_le_iff₀ (mul_pos p q),zero_mul]
  unfold upper rate
  constructor <;> intro h <;> linarith only [h]

theorem lowerSplit (ij : s i < s j) (jk : s j < s k) :
    lower a b s i j k ≤ rate s w i j k * r ↔
    term (a i-b j) (w i+w j) (s j-s i) r +
    term (a k-b j) (w k+w j) (s k-s j) r ≤ 0 := by
  have p := sub_pos.mpr ij
  have q := sub_pos.mpr jk
  rw [termValue,termValue,div_add_div _ _ p.ne' q.ne',div_le_iff₀ (mul_pos p q),zero_mul]
  unfold lower rate
  constructor <;> intro h <;> linarith only [h]

def below (A B : Finset I) (h v : I → ℝ) (r : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, h i-v i*r + (h j-v j*r) ≤ 0

theorem exchangeSides {A B : Finset I} {h v : I → ℝ} :
    below A B h v r ↔ below B A h v r := by
  constructor <;> intro ok i hi j hj <;> rw [add_comm] <;> exact ok j hj i hi

theorem envelopeTest {A B : Finset I} (h v : I → ℝ) (r : ℝ)
    (left : A.Nonempty) (right : B.Nonempty) :
    ∃ i ∈ A, ∃ j ∈ B,
      (∀ k ∈ A, h k-v k*r ≤ h i-v i*r) ∧ (∀ k ∈ B, h k-v k*r ≤ h j-v j*r) ∧
      (below A B h v r ↔ h i-v i*r + (h j-v j*r) ≤ 0) := by
  obtain ⟨i,hi,m⟩ := exists_max_image A (fun k => h k-v k*r) left
  obtain ⟨j,hj,n⟩ := exists_max_image B (fun k => h k-v k*r) right
  refine ⟨i,hi,j,hj,m,n,fun ok => ok i hi j hj,?_⟩
  exact fun le p hp q hq => (add_le_add (m p hp) (n q hq)).trans le

theorem belowMono {A B : Finset I} {h v : I → ℝ} {y : ℝ}
    (hw : ∀ i, 0 ≤ v i) (ok : below A B h v r) (le : r ≤ y) : below A B h v y := by
  intro p hp q hq
  apply LE.le.trans _ (ok p hp q hq)
  exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left le (hw p)) _)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left le (hw q)) _)

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre
