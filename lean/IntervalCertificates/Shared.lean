import IntervalCertificates.Transfer

/-! Disjoint deletion certificates. A better radius for each deleted colour
forces every attaining dual to hit all colours. No assumption of sparsity,
genericity, or uniqueness of the optimal multiplier is needed. -/
namespace IntervalCertificates
open Finset
open scoped Classical

noncomputable section

def rowMass {I : Type} [Fintype I] (u : I → ℝ) : ℕ :=
  (univ.filter (fun i => u i ≠ 0)).card

def matchingDual {I J : Type} [Fintype I] (M : I → J → ℝ) (b w : I → ℝ)
    (r : ℝ) (u : I → ℝ) : Prop :=
  Cancels M u ∧ dot u w = 1 ∧ -dot u b = r

def exactSize {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℝ) (b w : I → ℝ) (r : ℝ) (k : ℕ) : Prop :=
  (∃ x, Optimal M b w r x) ∧
  (∃ u, matchingDual M b w r u ∧ rowMass u = k) ∧
  ∀ u, matchingDual M b w r u → k ≤ rowMass u

theorem deletionLower {I J : Type} [Fintype I] [Fintype J] {k : ℕ}
    (M : I → J → ℝ) (b w : I → ℝ) (r : ℝ) (colour : I → Fin k)
    (drop : ∀ c, ∃ s x, 0 ≤ s ∧ s < r ∧
      ∀ i, colour i ≠ c → dot (M i) x ≤ b i + s * w i)
    (u : I → ℝ) (du : matchingDual M b w r u) : k ≤ rowMass u := by
  let S := univ.filter (fun i => u i ≠ 0)
  have hit : univ ⊆ S.image colour := by
    intro c _
    by_contra miss
    obtain ⟨s,x,hs,hr,hx⟩ := drop c
    let B := fun i => if colour i = c then dot (M i) x - s * w i else b i
    have hf : Feasible M B w s x := by
      refine ⟨hs, fun i => ?_⟩
      unfold B
      split
      · exact le_of_eq (sub_add_cancel _ _).symm
      · exact hx i (by assumption)
    have eq : dot u B = dot u b := by
      apply Finset.sum_congr rfl
      intro i _
      unfold B
      split
      · rename_i hi
        have zi : u i = 0 := by
          by_contra ne
          exact miss (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩,hi⟩)
        rw [zi,zero_mul,zero_mul]
      · rfl
    have lower := lowerBound du.1 du.2.1 hf
    rw [eq,du.2.2] at lower
    exact hr.not_ge lower
  have h := (card_le_card hit).trans card_image_le
  simpa [rowMass,S] using h

end

def checkDrops {I J : Type} [Fintype I] [Fintype J] {k : ℕ}
    (M : I → J → ℚ) (b w : I → ℚ) (r : ℚ) (colour : I → Fin k)
    (s : Fin k → ℚ) (x : Fin k → J → ℚ) : Bool :=
  decide (∀ c, 0 ≤ s c ∧ s c < r ∧ ∀ i, colour i ≠ c →
    dot (M i) (x c) ≤ b i + s c * w i)

theorem checkDropsSound {I J : Type} [Fintype I] [Fintype J] {k : ℕ}
    (M : I → J → ℚ) (b w : I → ℚ) (r : ℚ) (colour : I → Fin k)
    (s : Fin k → ℚ) (x : Fin k → J → ℚ)
    (ok : checkDrops M b w r colour s x = true)
    (u : I → ℝ) (du : matchingDual (realRows M) (castVec b) (castVec w) r u) :
    k ≤ rowMass u := by
  simp only [checkDrops, decide_eq_true_eq] at ok
  apply deletionLower _ _ _ _ colour _ u du
  intro c
  refine ⟨(s c : ℝ), castVec (x c), by exact_mod_cast (ok c).1,
    by exact_mod_cast (ok c).2.1, ?_⟩
  intro i hi
  unfold realRows
  rw [castDot]
  unfold castVec
  exact_mod_cast (ok c).2.2 i hi

theorem checkedExact {I J : Type} [Fintype I] [Fintype J] {k : ℕ}
    (M : I → J → ℚ) (b w : I → ℚ) (r : ℚ) (y : J → ℚ) (l : I → ℚ)
    (ok : checkQ M b w r y l = true) (pos : 0 < r)
    (size : (univ.filter (fun i => l i ≠ 0)).card = k)
    (small : ∀ u, matchingDual (realRows M) (castVec b) (castVec w) r u → k ≤ rowMass u) :
    exactSize (realRows M) (castVec b) (castVec w) r k := by
  obtain ⟨hc,hn,hb⟩ := (checkQ_iff.mp ok).2.resolve_left pos.ne'
  refine ⟨⟨_, checkQ_sound ok⟩, ⟨castVec l, ⟨castCancels.mpr hc, ?_, ?_⟩, ?_⟩,small⟩
  · rw [castDot,hn,Rat.cast_one]
  · rw [castDot]
    exact_mod_cast hb
  · simpa [rowMass,castVec] using size

/-- Shared family 7, label 3; indices start at zero. -/
def sharedRows : Fin 26 → Fin 6 → ℚ :=
  ![![-1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 1, 3, -2],
    ![1, 0, 0, -1, -3, 2],
    ![0, -1, 0, 1, -3, -2],
    ![0, 1, 0, -1, 3, 2],
    ![0, 0, -1, 1, 1, -2],
    ![0, 0, 1, -1, -1, 2],
    ![-1, 0, 0, 1, 2, -1],
    ![1, 0, 0, -1, -2, 1],
    ![0, -1, 0, 1, -3, -1],
    ![0, 1, 0, -1, 3, 1],
    ![0, 0, -1, 1, -2, -2],
    ![0, 0, 1, -1, 2, 2],
    ![-1, 0, 0, 1, -1, -1],
    ![1, 0, 0, -1, 1, 1]]

def sharedB (t : ℚ) : Fin 26 → ℚ :=
  ![10, 10, 18, 18, 20, 20, 5, 5, 7, 7, 9, 9, -4, 4, 0, 0, -4, 4, t-3, 3-t, -3, 3, 0, 0, -4, 4]

def sharedW : Fin 26 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3]

def sharePoint20 : Fin 6 → ℚ := ![-10, -234/17, -200/17, 5, 62/17, 137/17]
def shareDual20 : Fin 26 → ℚ := ![1/17, 0, 0, 0, 0, 0, 0, 1/17, 0, 0, 0, 0, 2/17, 0, 0, 1/17, 0, 0, 0, 3/17, 1/17, 0, 0, 0, 0, 0]
def shareGroup20 : Fin 26 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 4, 5, 0, 0, 0, 0, 0]
def shareLevel20 : Fin 6 → ℚ := ![93/34, 93/34, 5/2, 73/27, 7/60, 73/27]
def shareDrop20 : Fin 6 → Fin 6 → ℚ :=
  ![![-21/2, -433/34, -399/34, 5, 57/17, 135/17], ![10, 132/17, 149/17, 51/2, 57/17, 135/17], ![-19/6, -3/2, 79/6, -5, 11/3, -9], ![-10, -280/27, -344/27, 5, 110/27, 239/27], ![10, 35/3, 169/15, 107/60, -11/10, -52/15], ![-10, -454/27, -344/27, 5, 110/27, 239/27]]
theorem shareAccept20 :
    checkQ sharedRows (sharedB (20)) sharedW (47/17) sharePoint20 shareDual20 = true := by
  decide +kernel

theorem shareLower20 (u : Fin 26 → ℝ)
    (du : matchingDual (realRows sharedRows) (castVec (sharedB (20))) (castVec sharedW)
      ((47/17 : ℚ) : ℝ) u) : 6 ≤ rowMass u := by
  exact checkDropsSound sharedRows (sharedB (20)) sharedW (47/17) shareGroup20
    shareLevel20 shareDrop20 (by decide +kernel) u du

theorem shareExact20 :
    exactSize (realRows sharedRows) (castVec (sharedB (20))) (castVec sharedW)
      ((47/17 : ℚ) : ℝ) 6 := by
  exact checkedExact _ _ _ _ _ _ shareAccept20 (by decide +kernel)
    (by decide +kernel) shareLower20

end IntervalCertificates
