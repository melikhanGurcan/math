import IntervalCertificates.Tight
import IntervalCertificates.SharedCells

/- At each of these three knots both vertices have six rows. If both
   distinguishing coordinates are positive the support has size seven.
   Setting either coordinate to zero determines the other vertex. -/
namespace IntervalCertificates.Axis
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem liftPairVertex (t r : ℚ) (x : Fin 6 → ℚ) (v : Fin 26 → ℚ) (k : ℕ)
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

private theorem pairRestriction (t r : ℚ) (x : Fin 6 → ℚ) (v : Fin 26 → ℚ)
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

namespace PairCase2

private def x : Fin 6 → ℚ := ![10,18,214/15,-5,-74/15,-37/5]
private def v : Fin 26 → ℚ := ![0,4/35,0,1/35,0,0,1/7,0,0,0,0,0,0,1/7,0,0,0,0,9/35,0,1/35,0,0,0,0,0]
private def w : Fin 26 → ℚ := ![0,1/10,0,1/50,0,0,3/25,0,0,0,0,0,0,7/50,1/50,0,0,0,6/25,0,0,0,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (-50/3)) sharedW (11/5) x v = true := by
  decide +kernel

private def mask (x1 x3 x6 x13 x14 x18 x20 : ℝ) : Fin 26 → ℝ :=
  ![0,x1,0,x3,0,0,x6,0,0,0,0,0,0,x13,x14,0,0,0,x18,0,x20,0,0,0,0,0]

private theorem solve (x1 x3 x6 x13 x14 x18 x20 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x1 x3 x6 x13 x14 x18 x20))
    (hn : dot (mask x1 x3 x6 x13 x14 x18 x20) (castVec sharedW) = 1)
    (hm : rowMass (mask x1 x3 x6 x13 x14 x18 x20) = 6)
    (ha : 0 ≤ x20) (hb : 0 ≤ x14) :
    mask x1 x3 x6 x13 x14 x18 x20 = castVec v ∨ mask x1 x3 x6 x13 x14 x18 x20 = castVec w := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · left
    funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  rcases ha.eq_or_lt with hy | hq
  · right
    funext i
    fin_cases i <;> norm_num [mask,castVec,w] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hy]
  · have sub : ({1,3,6,13,14,18,20} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x1 x3 x6 x13 x14 x18 x20 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change x1 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x3 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x6 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x20 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
    have h := card_le_card sub
    have count : ({1,3,6,13,14,18,20} : Finset (Fin 26)).card = 7 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (7 : ℕ) ≤ 6) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-50/3)) (castVec sharedW) (11/5) u) (hm : rowMass u = 6) :
    u = castVec v ∨ u = castVec w := by
  have strict : ∀ i : Fin 26, i ∉ ({1,3,6,13,14,18,20} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-50/3) i + (11/5)*sharedW i := by
    decide +kernel
  have outside := pairRestriction (-50/3) (11/5) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 1) (u 3) (u 6) (u 13) (u 14) (u 18) (u 20) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 20
  have hg := du.1.1 14
  rw [H] at du hm
  rw [H]
  exact solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg

end PairCase2

open PairCase2 in
theorem pairKnot2 :
    ∃ v w : Fin 26 → ℝ, v ≠ w ∧ ∀ u,
      matchingDual (realRows sharedRows) (sharedRhs (-50/3)) (castVec sharedW) (11/5) u ∧ rowMass u = 6 ↔ u = v ∨ u = w := by
  have hv := liftPairVertex (-50/3) (11/5) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftPairVertex (-50/3) (11/5) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  refine ⟨castVec v, castVec w, ?_, ?_⟩
  · intro eq
    have bad := congrFun eq 20
    change ((1/35 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
    norm_num at bad
  · intro u
    constructor
    · exact fun h => one u h.1 h.2
    · rintro (rfl | rfl)
      · exact hv
      · exact hw

namespace PairCase3

private def x : Fin 6 → ℚ := ![10,18,394/27,-5,-98/27,-71/9]
private def v : Fin 26 → ℚ := ![0,1/10,0,1/50,0,0,3/25,0,0,0,0,0,0,7/50,1/50,0,0,0,6/25,0,0,0,0,0,0,0]
private def w : Fin 26 → ℚ := ![0,1/17,0,0,0,0,1/17,0,0,0,0,0,0,2/17,1/17,0,0,0,3/17,0,0,1/17,0,0,0,0]

private theorem ok : checkQ sharedRows (sharedB (-340/27)) sharedW (11/9) x v = true := by
  decide +kernel

private def mask (x1 x3 x6 x13 x14 x18 x21 : ℝ) : Fin 26 → ℝ :=
  ![0,x1,0,x3,0,0,x6,0,0,0,0,0,0,x13,x14,0,0,0,x18,0,0,x21,0,0,0,0]

private theorem solve (x1 x3 x6 x13 x14 x18 x21 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x1 x3 x6 x13 x14 x18 x21))
    (hn : dot (mask x1 x3 x6 x13 x14 x18 x21) (castVec sharedW) = 1)
    (hm : rowMass (mask x1 x3 x6 x13 x14 x18 x21) = 6)
    (ha : 0 ≤ x3) (hb : 0 ≤ x21) :
    mask x1 x3 x6 x13 x14 x18 x21 = castVec v ∨ mask x1 x3 x6 x13 x14 x18 x21 = castVec w := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · left
    funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  rcases ha.eq_or_lt with hy | hq
  · right
    funext i
    fin_cases i <;> norm_num [mask,castVec,w] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hy]
  · have sub : ({1,3,6,13,14,18,21} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x1 x3 x6 x13 x14 x18 x21 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change x1 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x3 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x6 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x21 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
    have h := card_le_card sub
    have count : ({1,3,6,13,14,18,21} : Finset (Fin 26)).card = 7 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (7 : ℕ) ≤ 6) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-340/27)) (castVec sharedW) (11/9) u) (hm : rowMass u = 6) :
    u = castVec v ∨ u = castVec w := by
  have strict : ∀ i : Fin 26, i ∉ ({1,3,6,13,14,18,21} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-340/27) i + (11/9)*sharedW i := by
    decide +kernel
  have outside := pairRestriction (-340/27) (11/9) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 1) (u 3) (u 6) (u 13) (u 14) (u 18) (u 21) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 3
  have hg := du.1.1 21
  rw [H] at du hm
  rw [H]
  exact solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg

end PairCase3

open PairCase3 in
theorem pairKnot3 :
    ∃ v w : Fin 26 → ℝ, v ≠ w ∧ ∀ u,
      matchingDual (realRows sharedRows) (sharedRhs (-340/27)) (castVec sharedW) (11/9) u ∧ rowMass u = 6 ↔ u = v ∨ u = w := by
  have hv := liftPairVertex (-340/27) (11/9) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftPairVertex (-340/27) (11/9) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  refine ⟨castVec v, castVec w, ?_, ?_⟩
  · intro eq
    have bad := congrFun eq 3
    change ((1/50 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
    norm_num at bad
  · intro u
    constructor
    · exact fun h => one u h.1 h.2
    · rintro (rfl | rfl)
      · exact hv
      · exact hw

namespace PairCase6

private def x : Fin 6 → ℚ := ![793/120,331/40,63/8,-193/120,-11/10,-52/15]
private def v : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,1/12,1/12,0,1/36,0,1/12,0,0,1/12,0,1/36,0,0]
private def w : Fin 26 → ℚ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,1/20,1/20,0,1/15,0,0,0,0,1/20,0,1/15,1/20,0]

private theorem ok : checkQ sharedRows (sharedB (-61/15)) sharedW (7/60) x v = true := by
  decide +kernel

private def mask (x13 x14 x16 x18 x21 x23 x24 : ℝ) : Fin 26 → ℝ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,x13,x14,0,x16,0,x18,0,0,x21,0,x23,x24,0]

private theorem solve (x13 x14 x16 x18 x21 x23 x24 : ℝ)
    (hc : Cancels (realRows sharedRows) (mask x13 x14 x16 x18 x21 x23 x24))
    (hn : dot (mask x13 x14 x16 x18 x21 x23 x24) (castVec sharedW) = 1)
    (hm : rowMass (mask x13 x14 x16 x18 x21 x23 x24) = 6)
    (ha : 0 ≤ x18) (hb : 0 ≤ x24) :
    mask x13 x14 x16 x18 x21 x23 x24 = castVec v ∨ mask x13 x14 x16 x18 x21 x23 x24 = castVec w := by
  have h0 := hc.2 ⟨0, by decide⟩
  have h1 := hc.2 ⟨1, by decide⟩
  have h2 := hc.2 ⟨2, by decide⟩
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [dot,Fin.sum_univ_succ,mask,realRows,castVec,sharedRows,sharedW]
    at h0 h1 h2 h3 h4 h5 hn
  rcases hb.eq_or_lt with hz | hp
  · left
    funext i
    fin_cases i <;> norm_num [mask,castVec,v] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hz]
  rcases ha.eq_or_lt with hy | hq
  · right
    funext i
    fin_cases i <;> norm_num [mask,castVec,w] <;>
      linarith only [h0,h1,h2,h3,h4,h5,hn,hy]
  · have sub : ({13,14,16,18,21,23,24} : Finset (Fin 26)) ⊆
        univ.filter (fun i => mask x13 x14 x16 x18 x21 x23 x24 i ≠ 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      simp only [mem_filter,mem_univ,true_and]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change x13 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x14 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x16 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x18 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x21 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x23 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
      · change x24 ≠ 0
        linarith only [h0,h1,h2,h3,h4,h5,hq,hp]
    have h := card_le_card sub
    have count : ({13,14,16,18,21,23,24} : Finset (Fin 26)).card = 7 := by decide
    unfold rowMass at hm
    rw [count,hm] at h
    exact False.elim ((by decide : ¬ (7 : ℕ) ≤ 6) h)

private theorem one (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (sharedRhs (-61/15)) (castVec sharedW) (7/60) u) (hm : rowMass u = 6) :
    u = castVec v ∨ u = castVec w := by
  have strict : ∀ i : Fin 26, i ∉ ({13,14,16,18,21,23,24} : Finset (Fin 26)) →
      dot (sharedRows i) x < sharedB (-61/15) i + (7/60)*sharedW i := by
    decide +kernel
  have outside := pairRestriction (-61/15) (7/60) x v _ ok strict
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at outside
  rw [← neg_div] at outside
  have hz := outside u du
  have H : u = mask (u 13) (u 14) (u 16) (u 18) (u 21) (u 23) (u 24) := by
    funext i
    fin_cases i <;> first | rfl | exact hz _ (by decide)
  have hf := du.1.1 18
  have hg := du.1.1 24
  rw [H] at du hm
  rw [H]
  exact solve _ _ _ _ _ _ _ du.1 du.2.1 hm hf hg

end PairCase6

open PairCase6 in
theorem pairKnot6 :
    ∃ v w : Fin 26 → ℝ, v ≠ w ∧ ∀ u,
      matchingDual (realRows sharedRows) (sharedRhs (-61/15)) (castVec sharedW) (7/60) u ∧ rowMass u = 6 ↔ u = v ∨ u = w := by
  have hv := liftPairVertex (-61/15) (7/60) x v 6 ok (by norm_num) (by decide +kernel)
  have hw := liftPairVertex (-61/15) (7/60) x w 6 (by decide +kernel) (by norm_num)
    (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one] at hv hw
  rw [← neg_div] at hv hw
  refine ⟨castVec v, castVec w, ?_, ?_⟩
  · intro eq
    have bad := congrFun eq 18
    change ((1/12 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) at bad
    norm_num at bad
  · intro u
    constructor
    · exact fun h => one u h.1 h.2
    · rintro (rfl | rfl)
      · exact hv
      · exact hw

end
end IntervalCertificates.Axis
#print axioms IntervalCertificates.Axis.pairKnot2
#print axioms IntervalCertificates.Axis.pairKnot3
#print axioms IntervalCertificates.Axis.pairKnot6
