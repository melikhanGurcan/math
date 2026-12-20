import IntervalCertificates.PairedEndpointShiftCuts

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Count the forced cuts, including an early cut in the high anchor regime. -/

variable {s : ℝ → ℝ} {T : Finset ℝ} {l u i c : ℝ} {n : ℕ}

theorem shiftFractional (ok : Admissible T s) (h : Pieces (Shifted s c T false) 1 2 n) :
    T.card + 1 ≤ n := by
  obtain ⟨S,small,mem⟩ := knots h (T := T) (fun _ _ b _ m => shiftCut ok b m)
  have sub : T ⊆ S := fun t m => mem t m (interiorRows ok t m).1 (interiorRows ok t m).2
  exact Nat.succ_le_of_lt ((card_le_card sub).trans_lt small)

theorem shiftUnit (ok : Admissible T s) (ord : l ≤ u)
    (h : Shifted s c T true l u) : charge T u ≤ charge T l + 1 := by
  classical
  rcases ord.eq_or_lt with e|e
  · rw [e]; omega
  have aux : ∃ r, ∀ t ∈ T, units u t ≤ units l t + (if t = r then 1 else 0) := by
    refine ⟨if l ∈ T then l else u,fun t m => ?_⟩
    rcases lt_trichotomy t l with a|a|a
    · simp [units,a,a.trans e]
    · subst t
      simp [units,e,m]
    rcases lt_trichotomy t u with b|b|b
    · exact (shiftCut ok h m a b).elim
    · subst t
      have k : l ∉ T := fun mem => shiftSpan ok h e mem m
      simp [units,k,e.not_gt,e.ne']
    simp [units,b.not_gt,b.ne',a.not_gt,a.ne']
  obtain ⟨r,g⟩ := aux
  have x := sum_le_sum g
  rw [sum_add_distrib] at x
  unfold charge
  exact x.trans (Nat.add_le_add_left (by simp; split <;> decide) _)

theorem shiftCharge (ok : Admissible T s) (h : Pieces (Shifted s c T true) l u n) :
    charge T u ≤ charge T l + n := by
  induction h with
  | leaf a b => exact shiftUnit ok a b
  | join _ _ p q => omega

theorem shiftLower (ok : Admissible T s) (first : i ∈ T)
    (small : ∀ t ∈ T, i ≤ t) (h : Pieces (Shifted s c T true) 1 2 n) :
    (if c ≤ threshold i then 2*T.card else 2*T.card+1) ≤ n := by
  have valid := interiorRows ok
  have full : charge T 2 = 2*T.card := by
    unfold charge
    calc
      _ = ∑ _t ∈ T, (2:ℕ) := sum_congr rfl fun t m => by simp [units,(valid t m).2]
      _ = _ := by simp [Nat.mul_comm]
  split
  · have z : charge T 1 = 0 := sum_eq_zero (fun t m => by
      have p := (valid t m).1
      simp [units,p.not_gt,p.ne'])
    have w := shiftCharge ok h
    omega
  rename_i high
  obtain ⟨x,a,p,j,r,q⟩ := firstLeaf h (by norm_num)
  have z : charge T x = 0 := by
    apply sum_eq_zero
    intro t mt
    have e : x < t := by
      rcases lt_trichotomy t x with b|b|b
      · exact (shiftCut ok p mt (valid _ mt).1 b).elim
      · subst t
        have d : threshold x ≤ threshold i :=
          beforeContact (valid _ mt).2 (small _ mt) (valid _ first).1.le
        exact (high ((shiftAnchor ok a mt p).trans d)).elim
      exact b
    simp [units,e.not_gt,e.ne']
  rcases q with e|e
  · subst x; omega
  have w := shiftCharge ok e
  omega

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
