import IntervalCertificates.Tight
import IntervalCertificates.SharedCells

/- Uniqueness of shortest normalized multipliers at ten interior knots.
   Rational witnesses give existence. A strict primal witness confines any
   competitor to seven rows. If a distinguishing coordinate of the longer
   vertex is positive, the competitor contains its entire support. If that
   coordinate is zero, the linear equations determine the short vertex. -/
namespace IntervalCertificates.Axis
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem liftVertex (t r : ℚ) (x : Fin 6 → ℚ) (v : Fin 26 → ℚ) (k : ℕ)
    (ok : checkQ sharedRows (sharedB t) sharedW r x v = true)
    (hr : 0 < r) (size : (univ.filter (fun i => v i ≠ 0)).card = k) :
    matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) r (castVec v) ∧
      rowMass (castVec v) = k := by
  rw [← sharedRhsCast]
  obtain ⟨hc,hn,hb⟩ := (checkQ_iff.mp ok).2.resolve_left hr.ne'
  refine ⟨⟨castCancels.mpr hc, ?_, ?_⟩,?_⟩
  · rw [castDot,hn,Rat.cast_one]
  · rw [castDot]
    exact_mod_cast hb
  · simpa [rowMass,castVec] using size

private theorem restrictRows (t r : ℚ) (x : Fin 6 → ℚ) (v : Fin 26 → ℚ)
    (I : Finset (Fin 26))
    (ok : checkQ sharedRows (sharedB t) sharedW r x v = true)
    (strict : ∀ i, i ∉ I → dot (sharedRows i) x < sharedB t i + r*sharedW i)
    (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) r u) :
    ∀ i, i ∉ I → u i = 0 := by
  rw [← sharedRhsCast] at du
  intro i hi
  apply Room.strictRowZero du (checkQ_sound ok).1
  unfold realRows
  rw [castDot]
  unfold castVec
  exact_mod_cast strict i hi

namespace Knot1

private def x : Fin 6 → ℚ := ![10,18,115/14,-5,-7,-27/7]
private def v : Fin 26 → ℚ := ![0,1/7,0,0,0,0,1/7,0,1/7,0,0,0,0,1/7,0,0,0,0,2/7,0,0,0,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (-27)) sharedW (34/7) x v = true := by
  decide +kernel

private def mask (x1 x3 x6 x8 x13 x18 x20 : ℝ) : Fin 26 → ℝ :=
  ![0,x1,0,x3,0,0,x6,0,x8,0,0,0,0,x13,0,0,0,0,x18,0,x20,0,0,0,0,0]

private theorem solve (x1 x3 x6 x8 x13 x18 x20 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x1 x3 x6 x8 x13 x18 x20))
    (hn : dot (mask x1 x3 x6 x8 x13 x18 x20) (castVec sharedW) = 1)
    (hm : rowMass (mask x1 x3 x6 x8 x13 x18 x20) = 5)
    (ha : 0 ≤ x8) (hb : 0 ≤ x3) :
    mask x1 x3 x6 x8 x13 x18 x20 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({1,3,6,13,18,20} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x1 x3 x6 x8 x13 x18 x20 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x1 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x3 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x6 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x20 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({1,3,6,13,18,20} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 5) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-27)) (castVec sharedW) (34/7) u) (hm : rowMass u = 5) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({1,3,6,8,13,18,20} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-27) i + (34/7)*sharedW i := by
    decide +kernel
  have outside := restrictRows (-27) (34/7) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  have hz := outside u du
  have H : u = mask (u 1) (u 3) (u 6) (u 8) (u 13) (u 18) (u 20) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 8
  have hg := du.1.1 3
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot1

open Knot1 in
theorem uniqueKnot1 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (-27)) (castVec sharedW) (34/7) u ∧ rowMass u = 5 := by
  have hv := liftVertex (-27) (34/7) x v 5 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot2

private def x : Fin 6 → ℚ := ![10,18,214/15,-5,-74/15,-37/5]
private def v : Fin 26 → ℚ := ![0,4/35,0,1/35,0,0,1/7,0,0,0,0,0,0,1/7,0,0,0,0,9/35,0,1/35,0,0,0,0,0]
private def w : Fin 26 → ℚ := ![0,1/10,0,1/50,0,0,3/25,0,0,0,0,0,0,7/50,1/50,0,0,0,6/25,0,0,0,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (-50/3)) sharedW (11/5) x v = true := by
  decide +kernel

end Knot2

open Knot2 in
theorem uniqueKnot2 :
    ¬ (∃! u, matchingDual (realRows sharedRows) (sharedRhs (-50/3)) (castVec sharedW) (11/5) u ∧ rowMass u = 6) := by
  have hv := liftVertex (-50/3) (11/5) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftVertex (-50/3) (11/5) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  intro h
  have bad := congrFun (h.unique hv hw) 20
  change ((1/35 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
  norm_num at bad

namespace Knot3

private def x : Fin 6 → ℚ := ![10,18,394/27,-5,-98/27,-71/9]
private def v : Fin 26 → ℚ := ![0,1/10,0,1/50,0,0,3/25,0,0,0,0,0,0,7/50,1/50,0,0,0,6/25,0,0,0,0,0,0,0]
private def w : Fin 26 → ℚ := ![0,1/17,0,0,0,0,1/17,0,0,0,0,0,0,2/17,1/17,0,0,0,3/17,0,0,1/17,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (-340/27)) sharedW (11/9) x v = true := by
  decide +kernel

end Knot3

open Knot3 in
theorem uniqueKnot3 :
    ¬ (∃! u, matchingDual (realRows sharedRows) (sharedRhs (-340/27)) (castVec sharedW) (11/9) u ∧ rowMass u = 6) := by
  have hv := liftVertex (-340/27) (11/9) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftVertex (-340/27) (11/9) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  intro h
  have bad := congrFun (h.unique hv hw) 3
  change ((1/50 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
  norm_num at bad

namespace Knot4

private def x : Fin 6 → ℚ := ![10,193/17,737/68,-5,-69/34,-109/17]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,3/34,3/34,0,0,0,2/17,0,0,3/34,0,0,0,1/34]

private theorem ok : checkQ sharedRows (sharedB (-21/2)) sharedW (29/34) x v = true := by
  decide +kernel

private def mask (x1 x6 x13 x14 x18 x21 x25 : ℝ) : Fin 26 → ℝ :=
  ![0,x1,0,0,0,0,x6,0,0,0,0,0,0,x13,x14,0,0,0,x18,0,0,x21,0,0,0,x25]

private theorem solve (x1 x6 x13 x14 x18 x21 x25 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x1 x6 x13 x14 x18 x21 x25))
    (hn : dot (mask x1 x6 x13 x14 x18 x21 x25) (castVec sharedW) = 1)
    (hm : rowMass (mask x1 x6 x13 x14 x18 x21 x25) = 5)
    (ha : 0 ≤ x25) (hb : 0 ≤ x1) :
    mask x1 x6 x13 x14 x18 x21 x25 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({1,6,13,14,18,21} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x1 x6 x13 x14 x18 x21 x25 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x1 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x6 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x21 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({1,6,13,14,18,21} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 5) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-21/2)) (castVec sharedW) (29/34) u) (hm : rowMass u = 5) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({1,6,13,14,18,21,25} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-21/2) i + (29/34)*sharedW i := by
    decide +kernel
  have outside := restrictRows (-21/2) (29/34) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 1) (u 6) (u 13) (u 14) (u 18) (u 21) (u 25) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 25
  have hg := du.1.1 1
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot4

open Knot4 in
theorem uniqueKnot4 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (-21/2)) (castVec sharedW) (29/34) u ∧ rowMass u = 5 := by
  have hv := liftVertex (-21/2) (29/34) x v 5 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  rw [← neg_div] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot5

private def x : Fin 6 → ℚ := ![85/12,31/4,31/4,-25/12,-1,-11/3]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,3/34,3/34,0,0,0,2/17,0,0,3/34,0,0,0,1/34]

private theorem ok : checkQ sharedRows (sharedB (-14/3)) sharedW (1/6) x v = true := by
  decide +kernel

private def mask (x13 x14 x16 x18 x21 x23 x25 : ℝ) : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,x13,x14,0,x16,0,x18,0,0,x21,0,x23,0,x25]

private theorem solve (x13 x14 x16 x18 x21 x23 x25 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x13 x14 x16 x18 x21 x23 x25))
    (hn : dot (mask x13 x14 x16 x18 x21 x23 x25) (castVec sharedW) = 1)
    (hm : rowMass (mask x13 x14 x16 x18 x21 x23 x25) = 5)
    (ha : 0 ≤ x25) (hb : 0 ≤ x16) :
    mask x13 x14 x16 x18 x21 x23 x25 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({13,14,16,18,21,23} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x13 x14 x16 x18 x21 x23 x25 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x16 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x21 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x23 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({13,14,16,18,21,23} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 5) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-14/3)) (castVec sharedW) (1/6) u) (hm : rowMass u = 5) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({13,14,16,18,21,23,25} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-14/3) i + (1/6)*sharedW i := by
    decide +kernel
  have outside := restrictRows (-14/3) (1/6) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 13) (u 14) (u 16) (u 18) (u 21) (u 23) (u 25) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 25
  have hg := du.1.1 16
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot5

open Knot5 in
theorem uniqueKnot5 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (-14/3)) (castVec sharedW) (1/6) u ∧ rowMass u = 5 := by
  have hv := liftVertex (-14/3) (1/6) x v 5 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  rw [← neg_div] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot6

private def x : Fin 6 → ℚ := ![793/120,331/40,63/8,-193/120,-11/10,-52/15]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,1/12,1/12,0,1/36,0,1/12,0,0,1/12,0,1/36,0,0]
private def w : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,1/20,1/20,0,1/15,0,0,0,0,1/20,0,1/15,1/20,0]

private theorem ok : checkQ sharedRows (sharedB (-61/15)) sharedW (7/60) x v = true := by
  decide +kernel

end Knot6

open Knot6 in
theorem uniqueKnot6 :
    ¬ (∃! u, matchingDual (realRows sharedRows) (sharedRhs (-61/15)) (castVec sharedW) (7/60) u ∧ rowMass u = 6) := by
  have hv := liftVertex (-61/15) (7/60) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftVertex (-61/15) (7/60) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  intro h
  have bad := congrFun (h.unique hv hw) 18
  change ((1/12 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
  norm_num at bad

namespace Knot7

private def x : Fin 6 → ℚ := ![793/120,331/40,63/8,-193/120,-11/10,-52/15]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1/10,0,0,1/10,0,0,0,1/10,1/10,0]

private theorem ok : checkQ sharedRows (sharedB (-23/6)) sharedW (7/60) x v = true := by
  decide +kernel

private def mask (x13 x14 x16 x19 x21 x23 x24 : ℝ) : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,x13,x14,0,x16,0,0,x19,0,x21,0,x23,x24,0]

private theorem solve (x13 x14 x16 x19 x21 x23 x24 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x13 x14 x16 x19 x21 x23 x24))
    (hn : dot (mask x13 x14 x16 x19 x21 x23 x24) (castVec sharedW) = 1)
    (hm : rowMass (mask x13 x14 x16 x19 x21 x23 x24) = 4)
    (ha : 0 ≤ x19) (hb : 0 ≤ x13) :
    mask x13 x14 x16 x19 x21 x23 x24 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({13,14,16,21,23,24} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x13 x14 x16 x19 x21 x23 x24 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x16 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x21 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x23 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x24 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({13,14,16,21,23,24} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 4) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-23/6)) (castVec sharedW) (7/60) u) (hm : rowMass u = 4) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({13,14,16,19,21,23,24} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-23/6) i + (7/60)*sharedW i := by
    decide +kernel
  have outside := restrictRows (-23/6) (7/60) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 13) (u 14) (u 16) (u 19) (u 21) (u 23) (u 24) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 19
  have hg := du.1.1 13
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot7

open Knot7 in
theorem uniqueKnot7 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (-23/6)) (castVec sharedW) (7/60) u ∧ rowMass u = 4 := by
  have hv := liftVertex (-23/6) (7/60) x v 4 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  rw [← neg_div] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot8

private def x : Fin 6 → ℚ := ![-13/6,-17/6,-11/6,0,1,5/3]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1/10,0,0,1/10,0,0,0,1/10,1/10,0]

private theorem ok : checkQ sharedRows (sharedB (20/3)) sharedW (7/6) x v = true := by
  decide +kernel

private def mask (x12 x15 x16 x19 x20 x23 x24 : ℝ) : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,x12,0,0,x15,x16,0,0,x19,x20,0,0,x23,x24,0]

private theorem solve (x12 x15 x16 x19 x20 x23 x24 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x12 x15 x16 x19 x20 x23 x24))
    (hn : dot (mask x12 x15 x16 x19 x20 x23 x24) (castVec sharedW) = 1)
    (hm : rowMass (mask x12 x15 x16 x19 x20 x23 x24) = 4)
    (ha : 0 ≤ x16) (hb : 0 ≤ x12) :
    mask x12 x15 x16 x19 x20 x23 x24 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({12,15,19,20,24} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x12 x15 x16 x19 x20 x23 x24 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · change x12 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x15 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x19 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x20 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x24 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({12,15,19,20,24} : Finset (Fin 26)).card = 5 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (5 : ℕ) ≤ 4) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (20/3)) (castVec sharedW) (7/6) u) (hm : rowMass u = 4) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({12,15,16,19,20,23,24} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (20/3) i + (7/6)*sharedW i := by
    decide +kernel
  have outside := restrictRows (20/3) (7/6) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  have hz := outside u du
  have H : u = mask (u 12) (u 15) (u 16) (u 19) (u 20) (u 23) (u 24) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 16
  have hg := du.1.1 12
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot8

open Knot8 in
theorem uniqueKnot8 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (20/3)) (castVec sharedW) (7/6) u ∧ rowMass u = 4 := by
  have hv := liftVertex (20/3) (7/6) x v 4 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot9

private def x : Fin 6 → ℚ := ![-10,-207/17,-683/68,5,111/34,131/17]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,3/34,0,0,3/34,0,0,0,2/17,3/34,0,0,0,1/34,0]

private theorem ok : checkQ sharedRows (sharedB (39/2)) sharedW (91/34) x v = true := by
  decide +kernel

private def mask (x0 x7 x12 x15 x19 x20 x24 : ℝ) : Fin 26 → ℝ :=
  ![x0,0,0,0,0,0,0,x7,0,0,0,0,x12,0,0,x15,0,0,0,x19,x20,0,0,0,x24,0]

private theorem solve (x0 x7 x12 x15 x19 x20 x24 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x0 x7 x12 x15 x19 x20 x24))
    (hn : dot (mask x0 x7 x12 x15 x19 x20 x24) (castVec sharedW) = 1)
    (hm : rowMass (mask x0 x7 x12 x15 x19 x20 x24) = 5)
    (ha : 0 ≤ x24) (hb : 0 ≤ x0) :
    mask x0 x7 x12 x15 x19 x20 x24 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({0,7,12,15,19,20} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x0 x7 x12 x15 x19 x20 x24 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x0 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x7 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x12 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x15 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x19 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x20 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({0,7,12,15,19,20} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 5) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (39/2)) (castVec sharedW) (91/34) u) (hm : rowMass u = 5) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({0,7,12,15,19,20,24} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (39/2) i + (91/34)*sharedW i := by
    decide +kernel
  have outside := restrictRows (39/2) (91/34) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  have hz := outside u du
  have H : u = mask (u 0) (u 7) (u 12) (u 15) (u 19) (u 20) (u 24) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 24
  have hg := du.1.1 0
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot9

open Knot9 in
theorem uniqueKnot9 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (39/2)) (castVec sharedW) (91/34) u ∧ rowMass u = 5 := by
  have hv := liftVertex (39/2) (91/34) x v 5 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

namespace Knot11

private def x : Fin 6 → ℚ := ![-10,-18,-51/4,5,7,65/8]
private def v : Fin 26 → ℚ := ![1/7,0,0,0,0,0,0,1/7,0,1/7,0,0,1/7,0,0,0,0,0,0,2/7,0,0,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (229/8)) sharedW (19/4) x v = true := by
  decide +kernel

private def mask (x0 x2 x7 x9 x12 x15 x19 : ℝ) : Fin 26 → ℝ :=
  ![x0,0,x2,0,0,0,0,x7,0,x9,0,0,x12,0,0,x15,0,0,0,x19,0,0,0,0,0,0]

private theorem solve (x0 x2 x7 x9 x12 x15 x19 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x0 x2 x7 x9 x12 x15 x19))
    (hn : dot (mask x0 x2 x7 x9 x12 x15 x19) (castVec sharedW) = 1)
    (hm : rowMass (mask x0 x2 x7 x9 x12 x15 x19) = 5)
    (ha : 0 ≤ x9) (hb : 0 ≤ x2) :
    mask x0 x2 x7 x9 x12 x15 x19 = castVec v := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  · have sub : ({0,2,7,12,15,19} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x0 x2 x7 x9 x12 x15 x19 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · change x0 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x2 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x7 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x12 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x15 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
      · change x19 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,ha,hp]
    have h := card_le_card sub
    have count : ({0,2,7,12,15,19} : Finset (Fin 26)).card = 6 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (6 : ℕ) ≤ 5) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (229/8)) (castVec sharedW) (19/4) u) (hm : rowMass u = 5) :
    u = castVec v := by
  have strict : ∀ i : Fin 26, i ∉ ({0,2,7,9,12,15,19} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (229/8) i + (19/4)*sharedW i := by
    decide +kernel
  have outside := restrictRows (229/8) (19/4) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  have hz := outside u du
  have H : u = mask (u 0) (u 2) (u 7) (u 9) (u 12) (u 15) (u 19) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 9
  have hg := du.1.1 2
  rw [H] at du hm
  exact H.trans (solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg)

end Knot11

open Knot11 in
theorem uniqueKnot11 :
    ∃! u, matchingDual (realRows sharedRows) (sharedRhs (229/8)) (castVec sharedW) (19/4) u ∧ rowMass u = 5 := by
  have hv := liftVertex (229/8) (19/4) x v 5 ok (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv
  exact ⟨_,hv,fun u h => one u h.1 h.2⟩

end
end IntervalCertificates.Axis
#print axioms IntervalCertificates.Axis.uniqueKnot1
#print axioms IntervalCertificates.Axis.uniqueKnot2
#print axioms IntervalCertificates.Axis.uniqueKnot3
#print axioms IntervalCertificates.Axis.uniqueKnot4
#print axioms IntervalCertificates.Axis.uniqueKnot5
#print axioms IntervalCertificates.Axis.uniqueKnot6
#print axioms IntervalCertificates.Axis.uniqueKnot7
#print axioms IntervalCertificates.Axis.uniqueKnot8
#print axioms IntervalCertificates.Axis.uniqueKnot9
#print axioms IntervalCertificates.Axis.uniqueKnot11
