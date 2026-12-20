import IntervalCertificates.SharedTriple

/- Eliminating a bounded clock and a common centre from closed interval rows. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset

variable {I : Type} {A : Finset I} {a b s : I → ℝ} {L U x : ℝ}

noncomputable def edge (s : I → ℝ) (L U : ℝ) (i j : I) : ℝ := if s i < s j then U else L

noncomputable def gap (a b s : I → ℝ) (L U : ℝ) (i j : I) : ℝ :=
  a i - b j + (s i - s j) * edge s L U i j

def upper (a b s : I → ℝ) (i j k : I) : ℝ :=
  (s k - s i) * a j - (s k - s j) * b i - (s j - s i) * b k

def lower (a b s : I → ℝ) (i j k : I) : ℝ :=
  (s k - s j) * a i + (s j - s i) * a k - (s k - s i) * b j

def admissible (A : Finset I) (a b s : I → ℝ) (L U : ℝ) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, gap a b s L U i j ≤ 0) ∧
  ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, s i < s j → s j < s k →
    upper a b s i j k ≤ 0 ∧ lower a b s i j k ≤ 0

theorem necessity (h : feasible A a b s L U) : admissible A a b s L U := by
  obtain ⟨c,z,lc,cu,hz⟩ := h
  constructor
  · intro i hi j hj
    unfold gap edge
    split
    · next h => linarith only [(hz i hi).1,(hz j hj).2,
          mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr cu)]
    · next h => linarith only [(hz i hi).1,(hz j hj).2,
          mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr lc)]
  intro i hi j hj k hk ij jk
  have u := sub_nonneg.mpr ij.le
  have v := sub_nonneg.mpr jk.le
  have w := sub_nonneg.mpr (ij.trans jk).le
  unfold upper lower
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hz j hj).1 w,
      mul_le_mul_of_nonneg_left (hz i hi).2 v, mul_le_mul_of_nonneg_left (hz k hk).2 u]
  · linarith only [mul_le_mul_of_nonneg_left (hz i hi).1 v,
      mul_le_mul_of_nonneg_left (hz k hk).1 u, mul_le_mul_of_nonneg_left (hz j hj).2 w]

theorem bounded (f : first A a b s L x) (lu : L ≤ U)
    (h : admissible A a b s L U) : x ≤ U := by
  rcases f.2.2 with e | ⟨p,hp,q,hq,t⟩
  · exact e ▸ lu
  have pq := h.1 p hp q hq
  simp only [gap,edge,if_pos t.1] at pq
  by_contra! hx
  linarith only [pq,t.2,mul_pos (sub_pos.mpr t.1) (sub_pos.mpr hx)]

theorem realize (f : first A a b s L x) (h : admissible A a b s L U) :
    ∃ z, ∀ i ∈ A, hit a b s i x z := by
  have atStart : ∀ i ∈ A, ∀ j ∈ A, s j ≤ s i → a i+s i*L ≤ b j+s j*L := by
    intro i hi j hj le
    have g := h.1 i hi j hj
    simp only [gap,edge,if_neg (not_lt.mpr le)] at g
    linarith only [g]
  have inside : ∀ i ∈ A, ∀ j ∈ A, s i ≤ s j → a i+s i*x ≤ b j+s j*x := by
    intro i hi j hj le
    rcases le.eq_or_lt with e | lt
    · have r := atStart i hi j hj e.ge
      rw [e] at r ⊢
      linarith only [r]
    · exact f.2.1 i hi j hj lt
  rcases f.2.2 with e | ⟨p,hp,q,hq,t⟩
  · apply common (l := fun i => a i + s i*x) (r := fun i => b i + s i*x)
    intro i hi j hj
    rcases le_total (s i) (s j) with le | le
    · exact inside i hi j hj le
    · rw [e]
      exact atStart i hi j hj le
  refine ⟨a p+s p*x,?_⟩
  intro k hk
  constructor
  · rw [t.2]
    rcases le_or_gt (s k) (s q) with le | lt
    · exact inside k hk q hq le
    have v := (h.2 p hp q hq k hk t.1 lt).2
    unfold lower at v
    by_contra! bad
    linarith only [v,congrArg (fun y => (s k-s q)*y) t.2,
      mul_pos (sub_pos.mpr t.1) (sub_pos.mpr bad)]
  · rcases le_or_gt (s p) (s k) with le | lt
    · exact inside p hp k hk le
    have v := (h.2 k hk p hp q hq lt t.1).1
    unfold upper at v
    by_contra! bad
    linarith only [v,congrArg (fun y => (s p-s k)*y) t.2,
      mul_pos (sub_pos.mpr t.1) (sub_pos.mpr bad)]

theorem eliminate (lu : L ≤ U) : feasible A a b s L U ↔ admissible A a b s L U := by
  refine ⟨necessity, fun h => ?_⟩
  obtain ⟨x,f⟩ := firstExists A a b s L
  obtain ⟨z,hz⟩ := realize f h
  exact ⟨x,z,f.1,bounded f lu h,hz⟩

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
