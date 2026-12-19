import IntervalCertificates.BoxCountLabels

/-! Every nonempty subset of the active pieces and every subset of the
zero-cost cancellations can be chosen independently. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ} {v : Point} {s : Choice}

def active (r d h : ℝ) : Finset (Fin 3) :=
  univ.filter (fun i => excess r d h = ![d/3,(3*d-3*h-2*r)/7,(3*d-8*r)/7] i)

def free (r d a b l h : ℝ) : Finset (Fin 4) :=
  univ.filter (fun i => ![center r 0 + 10 - d,a,b,h+l] i = 0)

def choices (r d a b l h : ℝ) : Finset Choice :=
  ((active r d h).powerset.erase ∅) ×ˢ (free r d a b l h).powerset

theorem memChoices : s ∈ choices r d a b l h ↔
    s.1 ≠ ∅ ∧ s.1 ⊆ active r d h ∧ s.2 ⊆ free r d a b l h := by
  rw [choices,mem_product,mem_erase,mem_powerset,mem_powerset,and_assoc]

theorem separation (hd : Domain r d a b l h) (hs : s ∈ choices r d a b l h)
    (hk : 3 ∈ s.2) : 2 ∉ s.1 := by
  obtain ⟨_,p,t⟩ := memChoices.mp hs
  intro hz
  have e : excess r d h = (3*d-8*r)/7 := (mem_filter.mp (p hz)).2
  have w : h+l = 0 := (mem_filter.mp (t hk)).2
  have q : (3*d-3*h-2*r)/7 ≤ excess r d h :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  linarith only [e,w,q,hd.lo,hd.hl]

private theorem extractEq {x y z : ℝ} (hx : 0 < x) (t : x*(y-z) = 0) : y = z :=
  sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hx.ne')

private theorem requireZero {x y : ℝ} (hx : 0 ≤ x) (t : 0 < x → y = 0) :
    x*y = 0 := by
  rcases hx.eq_or_lt with e|e
  · exact mul_eq_zero.mpr (.inl e.symm)
  · exact mul_eq_zero.mpr (.inr (t e))

theorem choosePositive (hv : Allowed r d a b l h v) :
    positive v ∈ choices r d a b l h := by
  refine memChoices.mpr ⟨?_,?_,?_⟩
  · apply nonempty_iff_ne_empty.mp
    have e : 0 < v.x ∨ 0 < v.y ∨ 0 < v.z := by
      by_contra! ne
      linarith only [hv.mass,ne]
    rcases e with x|y|z
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,x⟩⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_univ _,y⟩⟩
    · exact ⟨2,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  · intro i hi
    have e := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    fin_cases i
    · exact extractEq (x:=v.x) e hv.actX
    · exact extractEq (x:=v.y) e hv.actY
    · exact extractEq (x:=v.z) e hv.actZ
  · intro i hi
    have e := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    fin_cases i
    · exact (mul_eq_zero.mp hv.freeF).resolve_left (show 0 < v.f from e).ne'
    · exact (mul_eq_zero.mp hv.freeG).resolve_left (show 0 < v.g from e).ne'
    · exact (mul_eq_zero.mp hv.freeJ).resolve_left (show 0 < v.j from e).ne'
    · exact (mul_eq_zero.mp hv.freeK).resolve_left (show 0 < v.k from e).ne'

theorem allowedOfChoice (m : Mixture v) (hs : positive v ∈ choices r d a b l h) :
    Allowed r d a b l h v := by
  obtain ⟨_,p,t⟩ := memChoices.mp hs
  refine ⟨m,requireZero m.nx ?_,requireZero m.ny ?_,requireZero m.nz ?_,
    requireZero m.nf ?_,requireZero m.ng ?_,requireZero m.nj ?_,requireZero m.nk ?_⟩
  · intro e
    exact sub_eq_zero.mpr (mem_filter.mp (p (show 0 ∈ (positive v).1 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact sub_eq_zero.mpr (mem_filter.mp (p (show 1 ∈ (positive v).1 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact sub_eq_zero.mpr (mem_filter.mp (p (show 2 ∈ (positive v).1 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact (mem_filter.mp (t (show 0 ∈ (positive v).2 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact (mem_filter.mp (t (show 1 ∈ (positive v).2 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact (mem_filter.mp (t (show 2 ∈ (positive v).2 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2
  · intro e
    exact (mem_filter.mp (t (show 3 ∈ (positive v).2 from
      mem_filter.mpr ⟨mem_univ _,e⟩))).2

private def bit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else 0

private theorem bitNonneg {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : 0 ≤ bit S i := by
  unfold bit
  split <;> norm_num

private theorem bitPositive {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    0 < bit S i ↔ i ∈ S := by
  by_cases e : i ∈ S <;> simp [bit,e]

private theorem scalePositive {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    {t : ℝ} (ht : 0 < t) : 0 < bit S i / t ↔ i ∈ S := by
  rw [div_pos_iff_of_pos_right ht,bitPositive]

theorem realize (hs : s ∈ choices r d a b l h) :
    ∃ v, Allowed r d a b l h v ∧ positive v = s := by
  let t := 9*bit s.1 0 + 7*bit s.1 1 + 7*bit s.1 2
  have ht : 0 < t := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (memChoices.mp hs).1
    have e := (bitPositive _ _).mpr hi
    unfold t
    fin_cases i
    · linarith only [show 0 < bit s.1 0 from e,bitNonneg s.1 1,bitNonneg s.1 2]
    · linarith only [show 0 < bit s.1 1 from e,bitNonneg s.1 0,bitNonneg s.1 2]
    · linarith only [show 0 < bit s.1 2 from e,bitNonneg s.1 0,bitNonneg s.1 1]
  let w : Point := ⟨bit s.1 0/t,bit s.1 1/t,bit s.1 2/t,
    bit s.2 0,bit s.2 1,bit s.2 2,bit s.2 3⟩
  have m : Mixture w := by
    refine ⟨div_nonneg (bitNonneg _ _) ht.le,div_nonneg (bitNonneg _ _) ht.le,
      div_nonneg (bitNonneg _ _) ht.le,bitNonneg _ _,bitNonneg _ _,bitNonneg _ _,bitNonneg _ _,?_⟩
    dsimp only [w]
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
    exact div_self ht.ne'
  have e : positive w = s := by
    apply Prod.ext
    · ext i
      simp only [positive,mem_filter,mem_univ,true_and]
      fin_cases i
      · exact scalePositive s.1 0 ht
      · exact scalePositive s.1 1 ht
      · exact scalePositive s.1 2 ht
    · ext i
      simp only [positive,mem_filter,mem_univ,true_and]
      fin_cases i
      · exact bitPositive s.2 0
      · exact bitPositive s.2 1
      · exact bitPositive s.2 2
      · exact bitPositive s.2 3
  exact ⟨w,allowedOfChoice m (e.symm ▸ hs),e⟩

end
end IntervalCertificates.Axis.DelayBox.Count
