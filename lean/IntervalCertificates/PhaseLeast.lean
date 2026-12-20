import IntervalCertificates.PhaseQuota

namespace IntervalCertificates.Acoustic.Phase
open Finset
noncomputable section
variable {Q : ℝ → ℤ} (h : Nearest Q)
include h

theorem oddSymmetry (x : ℝ) : Q (-x) = -Q x := by
  refine uniquePoint ⟨h.err _,h.tie _⟩ ?_
  have e : |((-Q x:ℤ):ℝ)- -x| = |(Q x:ℝ)-x| := by
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
  refine ⟨e.trans_le (h.err x),fun g => ?_⟩
  obtain ⟨i,u⟩ := h.tie x (e.symm.trans g)
  exact ⟨-i,by omega⟩

theorem evenShift (x : ℝ) (n : ℤ) : Q (x + (n:ℝ)+n) = Q x + n+n := by
  refine uniquePoint ⟨h.err _,h.tie _⟩ ?_
  have e : |((Q x + n+n:ℤ):ℝ)-(x+(n:ℝ)+n)| = |(Q x:ℝ)-x| := by
    push_cast
    congr 1
    ring
  refine ⟨e.trans_le (h.err x),fun g => ?_⟩
  obtain ⟨i,u⟩ := h.tie x (e.symm.trans g)
  exact ⟨i+n,by omega⟩

theorem limits (s a : ℝ) : lo Q a ≤ inc Q s a ∧ inc Q s a ≤ hi Q a := by
  have g := increment h s a
  have k := increment h (a+s) (-a)
  rw [show a+s+ -a = s by ring,show 1/2+ -a = -(a-1/2) by ring,oddSymmetry h] at k
  rw [add_comm s a,add_comm (1/2) a] at g
  unfold inc lo hi
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

theorem quarterFails (p q : I → ℝ) :
    (¬ Committed Q (anchored p) (anchored q) (family I) (1/4)) ↔
      ∀ i, Hard Q (p i) (q i) := by
  constructor
  · intro g i
    by_contra! no
    unfold Hard at no
    apply g
    refine ⟨_,inFamily i,fun s t => (options p q i (by norm_num : (0:ℝ) ≤ 1/4)).mpr ?_⟩
    have a := limits h s (p i)
    have b := limits h t (q i)
    have l : inc Q s (p i) - inc Q t (q i) ≤ 1 := by omega
    have u : inc Q t (q i) - inc Q s (p i) ≤ 1 := by omega
    rw [show (4:ℝ)*(1/4) = 1 by norm_num]
    constructor <;> first | exact_mod_cast l | exact_mod_cast u
  · intro g f
    have := fixedLower p q h g f
    norm_num at this

/-- With a required origin and quota two, five total labels are
    necessary for zero adaptive and half-sample committed radius. -/
theorem fiveNecessary (p q : I → ℝ)
    (a : Adaptive Q (anchored p) (anchored q) (family I) 0)
    (b : ¬ Committed Q (anchored p) (anchored q) (family I) (1/4)) :
    5 ≤ Fintype.card (Option I) := by
  have e := (adaptiveZero p q).mp a
  have y := (quarterFails h p q).mp b
  have f : 4 ≤ (univ : Finset I).card := by
    apply fourNecessary h _ p q _ (fun i _ => y i)
    intro s t
    obtain ⟨i,u⟩ := e s t
    exact ⟨i,mem_univ _,u⟩
  rw [card_univ] at f
  rw [Fintype.card_option]
  omega

omit h [Fintype I] [DecidableEq I] in
theorem zeroLoss (r : ℝ) (p q : I → ℝ) (S : Finset I) :
    Adaptive Q p q {S} r ↔ Committed Q p q {S} r := by
  simp [Adaptive,Committed]

end
end IntervalCertificates.Acoustic.Phase
