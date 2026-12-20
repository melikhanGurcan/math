import IntervalCertificates.JointShortFront9
import IntervalCertificates.JointShortGap

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
/- The low-bit test is one-sided. Every count used as a lower bound
   in the second projection is realized in the original row. -/

theorem first : shadows 0 0 states0 := by
  rintro z s _ ⟨w,l,rfl⟩ _ _
  have n := List.length_eq_zero_iff.mp l
  subst w
  have table : ∀ z s, (states0 s).any (liveEq s (Terminal.startMask z)) = true := by
    decide +kernel
  obtain ⟨u,hu,m⟩ := List.any_eq_true.mp (table z s)
  have h := liveEq_ok m
  rw [Terminal.start_ok] at h
  refine ⟨u,hu,?_,?_⟩
  · intro i _ hi
    rw [← h i hi]
    exact ⟨fun _ _ => Iff.rfl,fun t => t⟩
  intro i _ hi
  rw [← h i hi]
  exact fun _ t => t

theorem check_loop : ∀ s, (states9 s).all (fun u =>
    (states6 s).any (compare 6 1 true s u)) = true := by decide +kernel

theorem closed (e : ℕ) : shadows 6 e states6 := by
  induction e with
  | zero =>
    have a := progress first (Or.inl rfl) edge1
    have b := progress a (Or.inl rfl) edge2
    have c := progress b (Or.inl rfl) edge3
    have d := progress c (Or.inl rfl) edge4
    have g := progress d (Or.inl rfl) edge5
    exact progress g (Or.inl rfl) edge6
  | succ e ih =>
    have a := progress ih (Or.inr rfl) edge7
    have b := progress a (Or.inr rfl) edge8
    exact reenter (progress b (Or.inr rfl) edge9) check_loop

theorem all_two : (states6 2).all (fun u => (normal u).testBit 2) = true := by
  decide +kernel

variable {k m : ℕ} {z : Bool} {P Q : Counts}

theorem forced (big : 3 ≤ k) (h : accepts z (3*k-3) P Q) (lim : ∀ c, Q c → c ≤ k)
    (p : P (3*k-3)) : P 2 := by
  obtain ⟨x,hx,o⟩ := h
  have b : bound 2 x (3*k-3+3) := by
    intro i hi v c g
    have t := lim c ((o.2 c).mpr ⟨i,hi,v,g⟩)
    omega
  have hit : full (3*k-3) 2 x := Or.inr ((o.1 _).mp p)
  rw [show 3*k-3 = 6+3*(k-3) by omega] at hx b hit
  obtain ⟨u,hu,l,_⟩ := closed (k-3) z 2 x hx b hit
  obtain ⟨i,hi,v,g⟩ := (normal_iff u 2).mp (List.all_eq_true.mp all_two u hu)
  exact (o.1 _).mpr ⟨i,hi,v,((l i hi v).1 2 le_rfl).mp g⟩

theorem gap_exact (z : Bool) (big : 3 ≤ k) :
    accepts z m (gap (3*k-3)) (gap k) ↔ 3*k-2 ≤ m := by
  constructor
  · intro h
    have p : gap (3*k-3) (3*k-3) := by unfold gap;omega
    have := Terminal.length_needed h p
    by_contra bad
    have he : m = 3*k-3 := by omega
    subst m
    exact (forced big h (fun _ h' => h'.2.2) p).2.1 rfl
  intro h
  exact Terminal.later (by omega) h (by_start z (family big))

theorem gap_real (big : 3 ≤ k) :
    PairAt m (gap (3*k-3)) (gap k) ↔ 3*k-2 ≤ m := by
  rw [← realIff bridgeVerified]
  exact gap_exact false big

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
