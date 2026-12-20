import IntervalCertificates.JointShortLevel19
import IntervalCertificates.JointShortExclusion
import IntervalCertificates.JointShortTwo

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
/- The width test for both starts. -/
theorem beginning : cover 0 0 layer0 := by
  rintro s _ ⟨w,hw,rfl⟩ _
  have h := List.length_eq_zero_iff.mp hw
  subst w
  refine Or.inr ⟨![0,0,0,0,0,0,0,0,0],?_,?_⟩
  · fin_cases s <;> exact List.mem_cons_self
  intro i _
  funext c
  rw [stretch_zero]
  fin_cases i <;> simp [decode,initial]

theorem reach6 : cover 6 0 layer6 := by
  have h1 := advance_rows beginning (Or.inl rfl) stops1 step1
  have h2 := advance_rows h1 (Or.inl rfl) stops2 step2
  have h3 := advance_rows h2 (Or.inl rfl) stops3 step3
  have h4 := advance_rows h3 (Or.inl rfl) stops4 step4
  have h5 := advance_rows h4 (Or.inl rfl) stops5 step5
  exact advance_rows h5 (Or.inl rfl) stops6 step6

theorem reach9 : cover 9 0 layer9 := by
  have h7 := advance_rows reach6 (Or.inl rfl) stops7 step7
  have h8 := advance_rows h7 (Or.inl rfl) stops8 step8
  exact advance_rows h8 (Or.inl rfl) stops9 step9

theorem reach12 : cover 12 0 layer12 := by
  have h10 := advance_rows reach9 (Or.inl rfl) stops10 step10
  have h11 := advance_rows h10 (Or.inl rfl) stops11 step11
  exact advance_rows h11 (Or.inl rfl) stops12 step12

theorem reach15 : cover 15 0 layer15 := by
  have h13 := advance_rows reach12 (Or.inl rfl) stops13 step13
  have h14 := advance_rows h13 (Or.inl rfl) stops14 step14
  exact advance_rows h14 (Or.inl rfl) stops15 step15

theorem reach16 : cover 16 0 layer16 := by
  exact advance_rows reach15 (Or.inl rfl) stops16 step16

theorem reset_check : ∀ s, (layer19 s).all (fun v =>
    (layer16 s).any (matchesStep v)) = true := by decide +kernel

theorem reset {e : ℕ} (h : cover 19 e layer19) : cover 16 (e+1) layer16 := by
  intro s x hx cap
  rw [show 16+3*(e+1) = 19+3*e by omega] at hx cap ⊢
  rcases h s x hx cap with t | ⟨v,hv,g⟩
  · exact Or.inl t
  obtain ⟨u,hu,m⟩ := List.any_eq_true.mp (List.all_eq_true.mp (reset_check s) v hv)
  rw [matchesStep_ok m,stretch_next] at g
  exact Or.inr ⟨u,hu,g⟩

theorem cycles (e : ℕ) : cover 16 e layer16 := by
  induction e with
  | zero => exact reach16
  | succ e ih =>
    have a := advance_rows ih (Or.inr ⟨rfl,by decide⟩) stops17 step17
    have b := advance_rows a (Or.inr ⟨rfl,by decide⟩) stops18 step18
    exact reset (advance_rows b (Or.inr ⟨rfl,by decide⟩) stops19 step19)

theorem complete (e : ℕ) : cover 18 e layer18 := by
  have a := advance_rows (cycles e) (Or.inr ⟨rfl,by decide⟩) stops17 step17
  exact advance_rows a (Or.inr ⟨rfl,by decide⟩) stops18 step18

variable {m k : ℕ} {P Q : Counts}

theorem shorten (big : 2 ≤ k) (hit : accepts true (3*k) P Q)
    (cap : ∀ c, Q c → c ≤ k) (small : ∀ c, P c → c+2 ≤ 3*k) :
    common (3*k-2) P Q := by
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|rfl|rfl|hi
  · exact end_rule reach6 end6.1 end6.2 (Or.inl rfl) (by decide) hit
      (fun c b => by have := cap c b;omega) small
  · exact end_rule reach9 end9.1 end9.2 (Or.inl rfl) (by decide) hit
      (fun c b => by have := cap c b;omega) small
  · exact end_rule reach12 end12.1 end12.2 (Or.inl rfl) (by decide) hit
      (fun c b => by have := cap c b;omega) small
  · exact end_rule reach15 end15.1 end15.2 (Or.inl rfl) (by decide) hit
      (fun c b => by have := cap c b;omega) small
  rw [show 3*k = 18+3*(k-6) by omega] at hit small ⊢
  exact end_rule (complete (k-6)) end18.1 end18.2 (Or.inr rfl) (by decide) hit
    (fun c b => by have := cap c b;omega) small

theorem width (z : Bool) (big : 2 ≤ k) (long : 3*k-2 ≤ m)
    (cap : ∀ c, Q c → c ≤ k) :
    accepts z m P Q ↔ accepts true (3*k) P Q ∧ ∀ c, P c → c ≤ m := by
  constructor
  · exact fun h => ⟨Terminal.at_cutoff (by omega) (by omega) cap h,
      fun _ p => Terminal.length_needed h p⟩
  rintro ⟨h,w⟩
  by_cases g : ∃ c, P c ∧ 3*k ≤ c+1
  · obtain ⟨a,rfl⟩ := Terminal.classify big g cap h
    apply ((Terminal.both_starts z big).mpr ?_).1
    refine ⟨?_,rfl⟩
    rcases a with rfl|rfl
    · exact Or.inl ⟨rfl,w _ ⟨by omega,le_rfl⟩⟩
    exact Or.inr ⟨rfl,w _ ⟨by omega,le_rfl⟩⟩
  have low : ∀ c, P c → c+2 ≤ 3*k := by
    intro c p
    have l : ¬ 3*k ≤ c+1 := fun t => g ⟨_,p,t⟩
    omega
  exact Terminal.later (by omega) long (by_start z (shorten big h cap low))

theorem real_width (big : 2 ≤ k) (long : 3*k-2 ≤ m)
    (cap : ∀ c, Q c → c ≤ k) :
    PairAt m P Q ↔ (∃ w : Prescribed.Word (3*k), Fits w true P Q) ∧ ∀ c, P c → c ≤ m := by
  rw [← realIff bridgeVerified,width false big long cap,bridgeVerified]

theorem word_width (z : Bool) (big : 2 ≤ k) (long : 3*k-2 ≤ m)
    (cap : ∀ c, Q c → c ≤ k) :
    (∃ w : Prescribed.Word m, Fits w z P Q) ↔
      (∃ w : Prescribed.Word (3*k), Fits w true P Q) ∧ ∀ c, P c → c ≤ m := by
  rw [← bridgeVerified,width z big long cap,bridgeVerified]

/-- A single word at the cutoff realizes the pair with either initial convention. -/
theorem shared (big : 2 ≤ k) (cap : ∀ c, Q c → c ≤ k) :
    common (3*k-2) P Q ↔ accepts true (3*k) P Q ∧ ∀ c, P c → c ≤ 3*k-2 := by
  constructor
  · exact fun h => (width true big le_rfl cap).mp (by_start true h)
  exact fun ⟨h,w⟩ => shorten big h cap (fun c p => by have := w c p;omega)

def reliable (z : Bool) (k n : ℕ) : Prop := ∀ m, n ≤ m →
    ∀ P Q : Counts, (∀ c, Q c → c ≤ k) →
      (accepts z m P Q ↔ accepts true (3*k) P Q ∧ ∀ c, P c → c ≤ m)

theorem sharp {n : ℕ} (z : Bool) (big : 3 ≤ k) :
    reliable z k n ↔ 3*k-2 ≤ n := by
  constructor
  · intro t
    by_contra bad
    have cap : ∀ c, gap k c → c ≤ k := fun _ h => h.2.2
    have cut : accepts true (3*k) (gap (3*k-3)) (gap k) :=
      (gap_exact true big).mpr (by omega)
    have hit := (t (3*k-3) (by omega) (gap (3*k-3)) _ cap).mpr
      ⟨cut,fun _ h => h.2.2⟩
    have := (gap_exact z big).mp hit
    omega
  exact fun l _ b _ _ cap => width z (by omega) (by omega) cap

theorem sharp_real_start {n : ℕ} (big : 2 ≤ k) :
    reliable false k n ↔ 3*k-2 ≤ n := by
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | h
  · constructor
    · intro t
      by_contra bad
      exact not_three ((t 3 (by omega) _ _ pair2_cap).mpr
        ⟨Terminal.later (by decide) (by decide) when_fixed,pair2_width⟩)
    exact fun l _ b _ _ cap => width false (by decide) (by omega) cap
  exact sharp false h

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
