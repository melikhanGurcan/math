import IntervalCertificates.JointHorizon

/- A test using bounded words even when there is no length constraint.
   The only numerical bound needed is on the minimal projection. -/
namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed
noncomputable section
variable {m k : ℕ} {w : Prescribed.Word m} {z : Bool} {P Q : ℕ → Prop}

theorem startZero : ∀ j b, stepB 0 0 b j = true → b = false := by decide +kernel

theorem fixedZero (w : Prescribed.Word m) : Silent (put 0 w) true := by
  intro p b g
  have e := g.2.2 rfl
  have y := g.1 0
  simp only [Fin.castSucc_zero,put,Fin.cons_zero,e] at y
  exact ⟨e,startZero _ _ y⟩

theorem forceBarrier (w : Prescribed.Word m) : Silent (put 0 (gate w)) false := by
  intro p b g
  have e := g.1 0
  have u := g.1 (Fin.succ 0)
  have t := g.1 (Fin.succ (Fin.succ 0))
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,gate,put,Fin.cons_succ,Fin.cons_zero] at e u t
  have v : ∀ i b j, stepB 0 i b j = true → (j = 0 ∨ j = 1) →
      i = 0 ∧ b = false := by decide +kernel
  apply v _ _ _ e
  rcases (pairTest _ _ _ _ _ u t).2.2 with a|a
  · exact Or.inl a.1
  · exact Or.inr a.1

theorem fitsStrip {a : Fin 7} (s : Silent (put a w) z) :
    Fits (put a w) z P Q ↔ Fits w true P Q := by
  unfold Fits
  rw [strip s,strip s]

theorem extendFixed (h : Fits w true P Q) (n : ℕ) :
    ∃ u : Prescribed.Word (m+n), Fits u true P Q := by
  induction n with
  | zero => exact ⟨w,h⟩
  | succ n ih =>
    obtain ⟨u,f⟩ := ih
    exact ⟨_,(fitsStrip (fixedZero u)).mpr f⟩

theorem unrestricted (h : Fits w true P Q) : PairAt (m+3) P Q := by
  rw [finiteAt]
  have empty : ∀ (w : Prescribed.Word (m+1)), Silent (put 2 w) true →
      Fits w true P Q → Fits (put 2 w) true P Q :=
    fun _ s => (fitsStrip s).mpr
  refine ⟨_,(fitsStrip (forceBarrier w)).mpr ?_⟩
  apply empty _ _ ((fitsStrip (fixedZero w)).mpr h)
  intro p b g
  have u := g.1 0
  have t := g.1 (Fin.succ 0)
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,put,Fin.cons_succ,Fin.cons_zero] at u t
  exact ⟨g.2.2 rfl,(pairTest _ _ _ _ _ u t).1⟩

theorem reduceOne {u : Prescribed.Word (m+1)} (h : Fits u z P Q)
    (cap : ∀ n, Q n → n ≤ k) (long : 3*k + (if z then 0 else 2) < m+1) :
    ∃ w : Prescribed.Word m, Fits w true P Q := by
  have s := forceSilent (u:=u) (z:=z) (k:=k)
    (fun n v => cap n (by rw [← h.2];exact v)) long
  let w : Prescribed.Word m := fun i => u i.succ
  have e : put (u 0) w = u := by
    funext i
    cases i using Fin.cases <;> simp [put,w]
  refine ⟨w,(fitsStrip (a:=u 0) (z:=z) ?_).mp ?_⟩
  · rw [e]
    exact s
  · rw [e]
    exact h

theorem fixedSuffix (h : Fits w true P Q) (cap : ∀ n, Q n → n ≤ k) (len : 3*k ≤ m) :
    ∃ v : Prescribed.Word (3*k), Fits v true P Q := by
  induction m with
  | zero =>
    have e : 0 = 3*k := by omega
    exact e ▸ (show ∃ v : Prescribed.Word 0, Fits v true P Q from ⟨w,h⟩)
  | succ m ih =>
    by_cases e : 3*k = m+1
    · rw [e]; exact ⟨w,h⟩
    obtain ⟨u,f⟩ := reduceOne h cap (by simp;omega)
    exact ih f (by omega)

/-- Above the cutoff the answer is independent of the length. -/
theorem stableTest (cap : ∀ n, Q n → n ≤ k) (len : 3*k+3 ≤ m) :
    PairAt m P Q ↔ ∃ v : Prescribed.Word (3*k), Fits v true P Q := by
  constructor
  · cases m with
    | zero => omega
    | succ m =>
      intro h
      obtain ⟨w,f⟩ := (finiteAt ..).mp h
      obtain ⟨v,g⟩ := reduceOne f cap (by simp;omega)
      exact fixedSuffix g cap (by omega)
  · rintro ⟨v,g⟩
    obtain ⟨u,f⟩ := extendFixed g (m-(3*k+3))
    have := unrestricted f
    rwa [show 3*k+(m-(3*k+3))+3 = m by omega] at this

/-- Exact joint prescription test, with no prescribed input length.
    The last alternative uses a fixed absent start. -/
theorem jointIff (cap : ∀ n, Q n → n ≤ k) :
    (∃ m, 1 ≤ m ∧ PairAt m P Q) ↔
    (∃ m, 1 ≤ m ∧ m ≤ 3*k+2 ∧ ∃ w : Prescribed.Word m, Fits w false P Q) ∨
    (∃ w : Prescribed.Word (3*k), Fits w true P Q) := by
  constructor
  · rintro ⟨m,l,h⟩
    by_cases s : m ≤ 3*k+2
    · exact Or.inl ⟨m,l,s,(finiteAt ..).mp h⟩
    · exact Or.inr ((stableTest cap (by omega : 3*k+3 ≤ m)).mp h)
  · rintro (⟨m,l,_,e⟩|⟨w,e⟩)
    · exact ⟨m,l,(finiteAt ..).mpr e⟩
    · exact ⟨_,by omega,unrestricted e⟩

end
end IntervalCertificates.Pentagons.Projection.Joint
