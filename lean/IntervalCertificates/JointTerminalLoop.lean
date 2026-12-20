import IntervalCertificates.JointTerminalCycle

/- Check one full repetition. The finite comparison includes both
   upper bounds, so there are no untested bits at large counts. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

def matchesStep (v u : Mask) := atAll 9 fun j =>
  let i := idx 9 (by decide) j
  decide (v i < 2^13 ∧ u i < 2^10) &&
    atAll 13 fun c => (v i).testBit c == (u i).testBit (squeeze (extra 1 i) c)

theorem matchesStep_ok {v u : Mask} (h : matchesStep v u = true) :
    decode v = stretch 1 (decode u) := by
  funext i c
  have z := all_ok _ _ h i.val i.isLt
  dsimp only at z
  rw [idx_val] at z
  obtain ⟨small,eq⟩ := Bool.and_eq_true _ _ |>.mp z
  obtain ⟨a,b⟩ := of_decide_eq_true small
  by_cases short : c < 13
  · exact congrArg (fun t => t = true) (eq_of_beq (all_ok _ _ eq c short))
  have large : 10 ≤ squeeze (extra 1 i) c := by unfold squeeze extra; split_ifs <;> omega
  have l := Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : 13 ≤ c)))
  have r := Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by decide) large))
  simp only [stretch,decode,l,r]

theorem cycle_check : ∀ s, (tab12 s).all (fun v => (tab9 s).any (matchesStep v)) = true := by
  decide +kernel

theorem restart {e : ℕ} (h : cover 12 e tab12) : cover 9 (e+1) tab9 := by
  intro s x hx cap hi
  rw [show 9+3*(e+1) = 12+3*e by omega] at hx cap hi
  obtain ⟨v,hv,g⟩ := h s x hx cap hi
  obtain ⟨u,hu,match'⟩ := List.any_eq_true.mp (List.all_eq_true.mp (cycle_check s) v hv)
  rw [matchesStep_ok match',stretch_next] at g
  exact ⟨u,hu,g⟩

theorem initial_cover : cover 0 0 tab0 := by
  rintro s _ ⟨a,ha,rfl⟩ _ _
  have z := List.length_eq_zero_iff.mp ha
  subst a
  refine ⟨fun _ => 0,?_,?_⟩
  · fin_cases s <;> exact List.mem_cons_self
  intro i _
  funext c
  simp [stretch_zero,initial,decode]

theorem six : cover 6 0 tab6 := by
  have a := advance_rows initial_cover (Or.inl rfl) step1
  have b := advance_rows a (Or.inl rfl) step2
  have c := advance_rows b (Or.inl rfl) step3
  have d := advance_rows c (Or.inl rfl) step4
  have f := advance_rows d (Or.inl rfl) step5
  exact advance_rows f (Or.inl rfl) step6

theorem triples (e : ℕ) : cover 9 e tab9 := by
  induction e with
  | zero =>
    have a := advance_rows six (Or.inl rfl) step7
    have b := advance_rows a (Or.inl rfl) step8
    exact advance_rows b (Or.inl rfl) step9
  | succ e ih =>
    have a := advance_rows ih (Or.inr ⟨rfl,by decide⟩) step10
    have b := advance_rows a (Or.inr ⟨rfl,by decide⟩) step11
    exact restart (advance_rows b (Or.inr ⟨rfl,by decide⟩) step12)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
