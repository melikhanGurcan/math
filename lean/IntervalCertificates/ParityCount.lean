import IntervalCertificates.ParitySigned
import Mathlib.Algebra.Ring.Parity

/- Removing the empty selection gives one more odd than even degree. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {X F : Finset E} {I : Finset V} {s t v : V}

theorem signedNonempty (h : Live g F I) :
    (∑ X ∈ (selections g F I).erase ∅, (-1 : ℤ)^degree g I X) = -1 := by
  have a : ∅ ∈ selections g F I := by simp [selections,Balanced,Incident]
  have z : degree g I ∅ = 0 := by simp [degree,Incident]
  have e := sum_erase_add (selections g F I) (fun X => (-1 : ℤ)^degree g I X) a
  dsimp only at e
  rw [signedSelections h,z,pow_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem splitSigns (L : Finset (Finset E)) (h :
    (∑ X ∈ L, (-1 : ℤ)^degree g I X) = -1) :
    (L.filter (fun X => Odd (degree g I X))).card =
    (L.filter (fun X => Even (degree g I X))).card + 1 := by
  have e (X : Finset E) :
      (-1 : ℤ)^degree g I X = (if Even (degree g I X) then 1 else 0) -
        (if Odd (degree g I X) then 1 else 0) := by
    rcases Nat.even_or_odd (degree g I X) with p|p
    · rw [p.neg_one_pow,if_pos p,if_neg (Nat.not_odd_iff_even.mpr p),sub_zero]
    · rw [p.neg_one_pow,if_neg (Nat.not_even_iff_odd.mpr p),if_pos p,zero_sub]
  simp_rw [e] at h
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const] at h
  simp only [nsmul_eq_mul,mul_one] at h
  omega

theorem oddOfSigned (L : Finset (Finset E)) (h :
    (∑ X ∈ L, (-1 : ℤ)^degree g I X) = -1) : Odd L.card := by
  have b := L.filter_card_add_filter_neg_card_eq_card (fun X => Even (degree g I X))
  have c := splitSigns L h
  simp only [Nat.not_even_iff_odd] at b
  refine ⟨(L.filter (fun X => Even (degree g I X))).card,?_⟩
  omega

theorem oddSelections (h : Live g F I) : Odd ((selections g F I).erase ∅).card :=
  oddOfSigned _ (signedNonempty h)

theorem oddRoute (hs : s ∉ I) (ht : t ∉ I) (ne : s ≠ t) (h : Reach g F s t) :
    Odd ((selections g F I).erase ∅).card := oddSelections (routeLive hs ht ne h)

end
end IntervalCertificates.PathParity
