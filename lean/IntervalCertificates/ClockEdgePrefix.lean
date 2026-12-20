import IntervalCertificates.ClockRepairJump
import Mathlib.Tactic.Ring

/- Two running extrema for the endpoint problem. The order may break
   slope ties arbitrarily. A highest-residual step cannot repeat a rate. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Prefix
open Finset
noncomputable section
variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r d t v e u : ℝ}

def low (a s w : I → ℝ) (x r : ℝ) (i : I) := a i - w i*r + s i*x
def high (b s w : I → ℝ) (x r : ℝ) (i : I) := b i + w i*r + s i*x

theorem toRight (i j : I) (le : s i ≤ s j) :
    gap a b s L U i j - (w i+w j)*r = low a s w U r i - high b s w U r j := by
  unfold gap edge low high
  rcases le.eq_or_lt with h|h
  · rw [h]
    ring
  rw [if_pos h]
  ring

theorem toLeft (i j : I) (le : s i ≤ s j) :
    gap a b s L U j i - (w j+w i)*r = low a s w L r j - high b s w L r i := by
  unfold gap edge low high
  rw [if_neg (not_lt.mpr le)]
  ring

/-- The extremizers may be any witnesses in the prefix. -/
theorem sweep (rank : I → ℕ) (sorted : ∀ i ∈ A, ∀ j ∈ A, rank i ≤ rank j → s i ≤ s j)
    (P Q : I → I)
    (p : ∀ j ∈ A, P j ∈ A ∧ rank (P j) ≤ rank j ∧
      ∀ i ∈ A, rank i ≤ rank j → low a s w U r i ≤ low a s w U r (P j))
    (q : ∀ j ∈ A, Q j ∈ A ∧ rank (Q j) ≤ rank j ∧
      ∀ i ∈ A, rank i ≤ rank j → high b s w L r (Q j) ≤ high b s w L r i) :
    (∀ d t, endpoints A a b s w L U d t → d-t*r ≤ v) ↔
    ∀ j ∈ A, low a s w U r (P j) - high b s w U r j ≤ v ∧
      low a s w L r j - high b s w L r (Q j) ≤ v := by
  constructor
  · intro h j hj
    obtain ⟨hp,rp,_⟩ := p j hj
    obtain ⟨hq,rq,_⟩ := q j hj
    constructor
    · rw [← toRight (L:=L) _ _ (sorted _ hp j hj rp)]
      exact h _ _ ⟨_,hp,_,hj,rfl,rfl⟩
    rw [← toLeft (U:=U) _ _ (sorted _ hq j hj rq)]
    exact h _ _ ⟨_,hj,_,hq,rfl,rfl⟩
  rintro h _ _ ⟨i,hi,j,hj,rfl,rfl⟩
  rcases le_total (rank i) (rank j) with l|l
  · rw [toRight i j (sorted i hi j hj l)]
    exact (sub_le_sub ((p j hj).2.2 i hi l) le_rfl).trans (h j hj).1
  rw [toLeft j i (sorted j hj i hi l)]
  exact (sub_le_sub le_rfl ((q i hi).2.2 j hj l)).trans (h i hi).2

/-- The chosen positive excess bounds all later minimum radii. -/
theorem advance (h : endpoints A a b s w L U d t) (pos : 0 < t)
    (bad : t*r < d) (hr : 0 ≤ r) :
    r < d/t ∧ certified A a b s w L U (d/t) := by
  have lt := (lt_div_iff₀ pos).mpr ((mul_comm r t).trans_lt bad)
  exact ⟨lt,hr.trans lt.le,d,t,endpointLine h,pos,(mul_div_cancel₀ d pos.ne').symm⟩

/-- Any later positive residual has a smaller rate, even if the
    maximizer at the old radius was not unique. -/
theorem slower (pos : 0 < t) (bad : t*r < d)
    (most : e-u*r ≤ d-t*r) (after : d/t ≤ v) (miss : u*v < e) :
    u < t := by
  have dt := (div_le_iff₀ pos).mp after
  have rv : r < v := lt_of_lt_of_le ((lt_div_iff₀ pos).mpr ((mul_comm r t).trans_lt bad)) after
  by_contra! hu
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr rv.le),most,dt,miss]

theorem shift (hr : 0 ≤ r) (hv : 0 ≤ v) :
    restored A (fun i => a i-w i*r) (fun i => b i+w i*r) s w L U v ↔
    restored A a b s w L U (r+v) := by
  have x : (fun i => a i-w i*r-w i*v) = fun i => a i-w i*(r+v) := by
    funext i; ring
  have y : (fun i => b i+w i*r+w i*v) = fun i => b i+w i*(r+v) := by
    funext i; ring
  unfold restored
  rw [x,y,and_iff_right hv,and_iff_right (add_nonneg hr hv)]

theorem combined (lu : L ≤ U) (cert : certified A a b s w L U r)
    (best : certified A (fun i => a i-w i*r) (fun i => b i+w i*r) s w L U v)
    (fit : restored A (fun i => a i-w i*r) (fun i => b i+w i*r) s w L U v) :
    restored A a b s w L U (r+v) ∧ ∀ u, restored A a b s w L U u → r+v ≤ u := by
  refine ⟨(shift cert.1 fit.1).mp fit,?_⟩
  intro u ok
  have le := certifiedBound lu cert ok
  have x := (shift (A:=A) (a:=a) (b:=b) (w:=w) (s:=s) (L:=L) (U:=U)
    cert.1 (sub_nonneg.mpr le)).mpr (by rwa [add_sub_cancel] )
  linarith only [certifiedBound lu best x]

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Prefix
