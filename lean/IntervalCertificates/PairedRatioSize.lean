import IntervalCertificates.PairedRatioContacts

/- Two lower bounds for the same finite contact family. A leaf may
   have zero length. Such leaves cannot help either size measure. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

inductive Pieces (P : ℝ → ℝ → Prop) : ℝ → ℝ → ℕ → Prop
  | leaf {l u} : l ≤ u → P l u → Pieces P l u 1
  | join {l x u i j} : Pieces P l x i → Pieces P x u j → Pieces P l u (i+j)

variable {P : ℝ → ℝ → Prop} {l u : ℝ} {n : ℕ} {T : Finset ℝ}

theorem forgetSize (h : Pieces P l u n) : Split P l u := by
  induction h with
  | leaf a b => exact .leaf a b
  | join _ _ a b => exact .join a b

theorem someSize (h : Split P l u) : ∃ n, Pieces P l u n := by
  induction h with
  | leaf a b => exact ⟨1,.leaf a b⟩
  | join _ _ a b =>
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    exact ⟨_,.join x y⟩

/-- All required internal knots occur among the join points. -/
theorem knots (h : Pieces P l u n) (obstruction :
    ∀ a b, P a b → ∀ t ∈ T, a < t → t < b → False) :
    ∃ S : Finset ℝ, S.card < n ∧ ∀ t ∈ T, l < t → t < u → t ∈ S := by
  classical
  induction h with
  | leaf _ c =>
    exact ⟨∅,by simp,fun t m x y => (obstruction _ _ c t m x y).elim⟩
  | @join a x b i j _ _ p q =>
    obtain ⟨I,a₁,h₁⟩ := p
    obtain ⟨J,a₂,h₂⟩ := q
    refine ⟨insert x (I ∪ J),?_,fun t m l r => ?_⟩
    · have := card_insert_le x (I ∪ J)
      have := card_union_le I J
      omega
    rcases lt_trichotomy t x with e|e|e
    · exact mem_insert_of_mem (mem_union_left _ (h₁ t m l e))
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_union_right _ (h₂ t m e r))

theorem fractionalLower (valid : ∀ t ∈ T, 1 < t ∧ t < 2)
    (h : Pieces (ContactCell T false) 1 2 n) : T.card + 1 ≤ n := by
  obtain ⟨S,small,mem⟩ := knots h (T := T)
    (fun _ _ c t m => forcedCut c m (valid t m).1 (valid t m).2)
  have sub : T ⊆ S := fun t m => mem t m (valid t m).1 (valid t m).2
  exact Nat.succ_le_of_lt ((card_le_card sub).trans_lt small)

/-- Every point in T contributes one unit on approach and one on departure. -/
def units (x t : ℝ) : ℕ := if t < x then 2 else if t = x then 1 else 0

def charge (T : Finset ℝ) (x : ℝ) : ℕ := ∑ t ∈ T, units x t

theorem oneUnit (valid : ∀ t ∈ T, 1 < t ∧ t < 2) (ord : l ≤ u)
    (c : ContactCell T true l u) : charge T u ≤ charge T l + 1 := by
  classical
  rcases ord.eq_or_lt with e|e
  · rw [e]; omega
  have aux : ∃ r, ∀ t ∈ T, units u t ≤ units l t + (if t = r then 1 else 0) := by
    refine ⟨if l ∈ T then l else u,fun t m => ?_⟩
    obtain ⟨ht,hu⟩ := valid t m
    rcases lt_trichotomy t l with a|a|a
    · simp [units,a,a.trans e]
    · subst t
      simp [units,e,m]
    rcases lt_trichotomy t u with b|b|b
    · exact (forcedCut c m ht hu a b).elim
    · subst t
      have k : l ∉ T := fun mem => affineEndpoints c e mem m (valid _ mem).1 hu
      simp [units,k,e.not_gt,e.ne']
    simp [units,b.not_gt,b.ne',a.not_gt,a.ne']
  obtain ⟨r,g⟩ := aux
  have x := sum_le_sum g
  rw [sum_add_distrib] at x
  unfold charge
  exact x.trans (Nat.add_le_add_left (by simp; split <;> decide) _)

theorem affineCharge (valid : ∀ t ∈ T, 1 < t ∧ t < 2)
    (h : Pieces (ContactCell T true) l u n) : charge T u ≤ charge T l + n := by
  induction h with
  | leaf a b => exact oneUnit valid a b
  | join _ _ p q => omega

theorem affineLower (valid : ∀ t ∈ T, 1 < t ∧ t < 2)
    (h : Pieces (ContactCell T true) 1 2 n) : 2*T.card ≤ n := by
  have a : charge T 1 = 0 := sum_eq_zero (fun t m => by
    have p := (valid t m).1
    simp [units,p.not_gt,p.ne'])
  have b : charge T 2 = 2*T.card := by
    unfold charge
    calc
      _ = ∑ _t ∈ T, (2:ℕ) := sum_congr rfl fun t m => by simp [units,(valid t m).2]
      _ = _ := by simp [Nat.mul_comm]
  simpa only [a,b,zero_add] using affineCharge valid h

end
end IntervalCertificates.Acoustic.Paired.Ratio
