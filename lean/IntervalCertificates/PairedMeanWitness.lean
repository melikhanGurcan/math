import IntervalCertificates.PairedMeanCore

/- A finite construction of a common point using only field operations
   and comparisons. The first argument of pairPoint is the higher share. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

def err (k x E a : ℝ) := E-k*(x-a)^2

def crossing (k x y E F : ℝ) :=
  (F-E+k*(x^2-y^2))/(2*k*(x-y))

def pairPoint (k x y E F : ℝ) :=
  if x ≤ y then x else if 0 ≤ err k x E y then y else
    if 0 ≤ err k y F x then x else crossing k x y E F

variable {k x y E F a : ℝ} {ι : Type*} {p e : ι → ℝ} {g : ℝ}

theorem crossingFacts (hk : 0 < k) (lt : y < x) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (lo : err k x E y < 0) (hi : err k y F x < 0) :
    let b := crossing k x y E F
    y < b ∧ b < x ∧ err k x E b = err k y F b := by
  let b := crossing k x y E F
  have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hk) (sub_pos.mpr lt)
  have eq : b*(2*k*(x-y)) = F-E+k*(x^2-y^2) := div_mul_cancel₀ _ pos.ne'
  unfold err at lo hi
  change y < b ∧ b < x ∧ err k x E b = err k y F b
  refine ⟨?_,?_,?_⟩
  · apply (mul_lt_mul_iff_left₀ pos).mp
    linarith only [lo,hF,eq]
  · apply (mul_lt_mul_iff_left₀ pos).mp
    linarith only [hi,hE,eq]
  unfold err
  linarith only [eq]

theorem atShare (ha : a < 1) (g k x E z : ℝ) :
    (1-a)*cost g k x E z (ratio a) = err k x E a + (a-x)*(z-g+k*a) := by
  have t : (1-a)*ratio a = a := mul_div_cancel₀ _ (sub_pos.mpr ha).ne'
  have u : (1-a)*(1+ratio a) = 1 := by rw [mul_add,t]; ring
  unfold cost dev err
  rw [mul_add,← mul_assoc,u,← mul_assoc (1-a),mul_sub,t,mul_left_comm (1-a) x,u]
  ring

theorem pairFeasible (hp : ∀ i, 0 < p i ∧ p i < 1) (h : Valid p e g k)
    (hk : 0 < k) (i j : ι) :
    let b := pairPoint k (p i) (p j) (e i) (e j)
    b ≤ p i ∧ 0 ≤ err k (p i) (e i) b ∧
      (p j < p i → p j ≤ b ∧ 0 ≤ err k (p j) (e j) b) := by
  have E := ownSlack hp h i
  have F := ownSlack hp h j
  have mine (i : ι) : 0 ≤ err k (p i) (e i) (p i) := by
    simpa [err] using ownSlack hp h i
  unfold pairPoint
  split
  · rename_i l
    exact ⟨le_rfl,mine i,fun t => (l.not_gt t).elim⟩
  rename_i l
  have lt := not_le.mp l
  split
  · rename_i left
    exact ⟨lt.le,left,fun _ => ⟨le_rfl,mine j⟩⟩
  rename_i left
  split
  · rename_i right
    exact ⟨le_rfl,mine i,fun _ => ⟨lt.le,right⟩⟩
  rename_i right
  let b := crossing k (p i) (p j) (e i) (e j)
  obtain ⟨lo,hi,eq⟩ := crossingFacts hk lt E F (not_le.mp left) (not_le.mp right)
  have hb : b < 1 := hi.trans (hp i).2
  obtain ⟨z,hz⟩ := h (ratio b) (div_pos ((hp j).1.trans lo) (sub_pos.mpr hb))
  have fact (t : ι) := mul_nonneg (sub_nonneg.mpr hb.le) (hz t)
  have ok : 0 ≤ err k (p i) (e i) b := by
    rcases le_total 0 (z-g+k*b) with hz'|hz'
    · have d := fact i
      rw [atShare hb] at d
      exact d.trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi.le) hz'))
    rw [eq]
    have d := fact j
    rw [atShare hb] at d
    exact d.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo.le) hz'))
  exact ⟨hi.le,ok,fun _ => ⟨lo.le,eq ▸ ok⟩⟩

theorem closer (hk : 0 < k) (ok : 0 ≤ err k x E a) (h : (x-y)^2 ≤ (x-a)^2) :
    0 ≤ err k x E y :=
  ok.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h hk.le) _)

/-- Take the least pair point for each higher share, then the greatest
    of those minima. The crossing case also covers singleton intersections. -/
theorem common [Fintype ι] [Nonempty ι]
    (hp : ∀ i, 0 < p i ∧ p i < 1) (h : Valid p e g k) (hk : 0 < k) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (∀ i, 0 ≤ err k (p i) (e i) a) ∧
      ∃ i j, a = pairPoint k (p i) (p j) (e i) (e j) := by
  classical
  let q i j := pairPoint k (p i) (p j) (e i) (e j)
  choose t _ best using fun i => exists_min_image univ (q i) univ_nonempty
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun j => q j (t j)) univ_nonempty
  let a := q i (t i)
  have ai : a ≤ p i := (pairFeasible hp h hk i (t i)).1
  have pos : 0 < a := by
    by_cases hlt : p (t i) < p i
    · exact (hp _).1.trans_le ((pairFeasible hp h hk i (t i)).2.2 hlt).1
    simp [a,q,pairPoint,le_of_not_gt hlt,(hp i).1]
  refine ⟨a,pos,ai.trans_lt (hp i).2,fun j => ?_,i,t i,rfl⟩
  rcases le_or_gt a (p j) with l|l
  · apply closer hk (pairFeasible hp h hk j (t j)).2.1
    have b : q j (t j) ≤ a := mx j (mem_univ _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr l) (sub_le_sub_left b _) 2
  obtain ⟨lo,ok⟩ := (pairFeasible hp h hk i j).2.2 (l.trans_le ai)
  apply closer hk ok
  have b : a ≤ q i j := best i j (mem_univ _)
  change (p j - a)^2 ≤ (p j - q i j)^2
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr l.le) (sub_le_sub_right b (p j)) 2]

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
