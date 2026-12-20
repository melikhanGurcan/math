import IntervalCertificates.PairedSlice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/- A difference of two means on a finite family.
   A common lower bound on all pair segments extends to the convex hull. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio

open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def gap (n v w τ r : ℝ) : ℝ := v - τ*n - r*w

def slope (n m r : ℝ) : ℝ := r*m - n

def mix (x y t : ℝ) : ℝ := (1-t)*x + t*y

def Segments (n m v w : ι → ℝ) (τ : ℝ) : Prop :=
  ∀ i j t, 0 ≤ t → t ≤ 1 →
    τ ≤ mix (v i) (v j) t / mix (n i) (n j) t - mix (w i) (w j) t / mix (m i) (m j) t

def Centres (n m v w : ι → ℝ) (τ : ℝ) : Prop :=
  ∀ r, ∃ z, ∀ i, 0 ≤ gap (n i) (v i) (w i) τ r + z*slope (n i) (m i) r

/-- Finite elimination of a scalar. A violating pair has slopes of opposite signs. -/
theorem intervals (g d : ι → ℝ)
    (zeros : ∀ i, d i = 0 → 0 ≤ g i)
    (pairs : ∀ i j, 0 < d i → d j < 0 → g i * d j ≤ g j * d i) :
    ∃ z, ∀ i, 0 ≤ g i + z*d i := by
  classical
  let S := univ.filter fun i => 0 < d i
  let T := univ.filter fun i => d i < 0
  let f := fun i => -g i / d i
  have lo (i : ι) (h : 0 < d i) (z : ℝ) (a : f i ≤ z) : 0 ≤ g i + z*d i :=
    by linarith [(div_le_iff₀ h).mp a]
  have hi (i : ι) (h : d i < 0) (z : ℝ) (a : z ≤ f i) : 0 ≤ g i + z*d i :=
    by linarith [(le_div_iff_of_neg h).mp a]
  by_cases hs : S.Nonempty
  · obtain ⟨i,u,best⟩ := exists_max_image S f hs
    have pos := (mem_filter.mp u).2
    refine ⟨f i,fun j => ?_⟩
    rcases lt_trichotomy (d j) 0 with h|h|h
    · refine hi j h _ ((le_div_iff_of_neg h).mpr ?_)
      apply (mul_le_mul_iff_left₀ pos).mp
      have e : d i * f i = -g i := mul_div_cancel₀ _ pos.ne'
      rw [mul_comm _ (d i),mul_comm _ (d i),← mul_assoc,e]
      linarith [pairs i j pos h]
    · simpa [h] using zeros j h
    exact lo j h _ (best j (mem_filter.mpr ⟨mem_univ _,h⟩))
  by_cases ht : T.Nonempty
  · obtain ⟨i,_,best⟩ := exists_min_image T f ht
    refine ⟨f i, fun j => ?_⟩
    rcases lt_trichotomy (d j) 0 with h|h|h
    · exact hi j h _ (best j (mem_filter.mpr ⟨mem_univ _,h⟩))
    · simpa [h] using zeros j h
    exact (hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim
  refine ⟨0,fun j => ?_⟩
  rcases lt_trichotomy (d j) 0 with h|h|h
  · exact (ht ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim
  · simpa [h] using zeros j h
  exact (hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim

theorem mixPos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (a : 0 ≤ t) (b : t ≤ 1) :
    0 < mix x y t := by
  rcases a.eq_or_lt with h|h
  · simpa [mix,← h] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b) hx.le) (mul_pos h hy)

theorem gapAtZero {n m v w τ r : ℝ} (hn : 0 < n) (hm : 0 < m)
    (h : slope n m r = 0) (a : τ ≤ v/n-w/m) : 0 ≤ gap n v w τ r := by
  have e : r = n/m := (eq_div_iff hm.ne').mpr (sub_eq_zero.mp h)
  have q : gap n v w τ r = Slice.cost n m v w τ 0 (n/m) := by
    rw [e]
    unfold gap Slice.cost
    ring
  rw [q,Slice.atCounts hn hm,sub_zero]
  exact mul_nonneg hn.le (sub_nonneg.mpr a)

variable {n m v w : ι → ℝ} {τ : ℝ}

/-- The positive and negative slopes determine complementary mixing weights.
    This supplies centres even for ratios outside the range of the data. -/
theorem segmentsToCentres (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (a : Segments n m v w τ) : Centres n m v w τ := by
  intro r
  let d i := slope (n i) (m i) r
  let g i := gap (n i) (v i) (w i) τ r
  apply intervals g d
  · intro i hi
    apply gapAtZero (hn i) (hm i) hi
    simpa [mix] using a i i 0 le_rfl zero_le_one
  intro i j hi hj
  have pos : 0 < d i - d j := sub_pos.mpr (hj.trans hi)
  let t := d i / (d i - d j)
  have ha : 0 ≤ t := (div_pos hi pos).le
  have hb : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  have e : t*(d i-d j) = d i := div_mul_cancel₀ _ pos.ne'
  have eq : slope (mix (n i) (n j) t) (mix (m i) (m j) t) r = 0 := by
    unfold d slope at e
    unfold slope mix
    linarith
  have h := gapAtZero (mixPos (hn i) (hn j) ha hb) (mixPos (hm i) (hm j) ha hb)
    eq (a i j t ha hb)
  have p : 0 ≤ (1-t)*g i + t*g j := by
    unfold g gap
    unfold gap mix at h
    linarith
  have k := mul_nonneg p pos.le
  linarith [congrArg (fun x => x * g i) e,congrArg (fun x => x * g j) e]

/-- A single scalar certificate can be used directly on the schedule's own ratio. -/
theorem own {N M V W z : ℝ} (hn : 0 < N) (hm : 0 < M)
    (p : 0 ≤ gap N V W τ (N/M) + z*slope N M (N/M)) : τ ≤ V/N-W/M := by
  have e : gap N V W τ (N/M) + z*slope N M (N/M) =
      Slice.cost N M V W (τ+z) z (N/M) := by unfold gap slope Slice.cost; ring
  rw [e,Slice.atCounts hn hm,add_sub_cancel_right] at p
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right p hn)

omit [Fintype ι] in
theorem centresToSegments (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (a : Centres n m v w τ) : Segments n m v w τ := by
  intro i j t ht hu
  obtain ⟨z,h⟩ := a (mix (n i) (n j) t / mix (m i) (m j) t)
  apply own (z := z) (mixPos (hn i) (hn j) ht hu) (mixPos (hm i) (hm j) ht hu)
  have p := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (h i)) (mul_nonneg ht (h j))
  unfold gap slope mix at *
  linarith only [p]

theorem pairCriterion (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) :
    Segments n m v w τ ↔ Centres n m v w τ :=
  ⟨segmentsToCentres hn hm,centresToSegments hn hm⟩

def total (α x : ι → ℝ) : ℝ := ∑ i, α i * x i

/-- Normalization of weights is optional because both means have degree zero. -/
theorem weighted (a : Centres n m v w τ) (α : ι → ℝ) (ha : ∀ i, 0 ≤ α i)
    (hn : 0 < total α n) (hm : 0 < total α m) :
    τ ≤ total α v / total α n - total α w / total α m := by
  obtain ⟨z,h⟩ := a (total α n / total α m)
  apply own (z := z) hn hm
  set r := total α n / total α m
  have p := sum_nonneg (s := univ) (fun i _ => mul_nonneg (ha i) (h i))
  unfold gap slope at p ⊢
  unfold total
  simpa only [mul_add,mul_sub,mul_sum,sum_add_distrib,sum_sub_distrib,
    mul_comm,mul_assoc,mul_left_comm] using p

def Hull (n m v w : ι → ℝ) (τ : ℝ) : Prop :=
  ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → (∑ i, α i) = 1 →
    τ ≤ total α v / total α n - total α w / total α m

theorem totalPos (hn : ∀ i, 0 < n i) (α : ι → ℝ) (ha : ∀ i, 0 ≤ α i)
    (norm : ∑ i, α i = 1) : 0 < total α n := by
  have e : ∃ i, 0 < α i := by
    by_contra bad
    have h (i : ι) : α i = 0 := le_antisymm (le_of_not_gt (fun p => bad ⟨i,p⟩)) (ha i)
    simp [h] at norm
  obtain ⟨i,h⟩ := e
  exact sum_pos' (fun j _ => mul_nonneg (ha j) (hn j).le)
    ⟨i,mem_univ _,mul_pos h (hn i)⟩

theorem hullCriterion (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) :
    Segments n m v w τ ↔ Hull n m v w τ := by
  classical
  constructor
  · intro a α ha norm
    exact weighted (segmentsToCentres hn hm a) α ha (totalPos hn α ha norm) (totalPos hm α ha norm)
  intro h i j t ht hu
  let α := fun k : ι => (if k = i then 1-t else 0) + (if k = j then t else 0)
  have ha (k : ι) : 0 ≤ α k := by
    unfold α
    split_ifs <;> linarith
  have norm : ∑ k, α k = 1 := by simp [α,sum_add_distrib]
  have mixEq (x : ι → ℝ) : total α x = mix (x i) (x j) t := by
    simp [total,mix,α,add_mul,sum_add_distrib,ite_mul]
  simpa only [mixEq] using h α ha norm

end
end IntervalCertificates.Acoustic.Paired.Ratio
