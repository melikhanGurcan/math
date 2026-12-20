import IntervalCertificates.ClockRepairPivot

/- Exact comparison jumps. A batch may be the initial endpoint tests,
   the exterior tests of one pivot, or even a single violated comparison.
   The finite set used to prove existence need not be materialized. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r y : ℝ}
variable {F : ℝ → ℝ → Prop}

def blocked (A : Finset I) (a b s w : I → ℝ) (L U : ℝ) : Prop :=
  ∃ d, line A a b s w L U d 0 ∧ 0 < d

def certified (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ d t, line A a b s w L U d t ∧ 0 < t ∧ d = t*r

def batch (F : ℝ → ℝ → Prop) (r y : ℝ) : Prop :=
  r < y ∧ satisfies F y ∧ ∃ d t, F d t ∧ 0 < t ∧ d = t*y

theorem blockedAll (lu : L ≤ U) (b0 : blocked A a b s w L U) :
    ∀ v, ¬ restored A a b s w L U v := by
  obtain ⟨d,f,hd⟩ := b0
  intro v h
  exact hd.not_ge (by simpa only [zero_mul] using (weighted lu).mp h d 0 f)

theorem zeroCertified (A : Finset I) (a b s w : I → ℝ) (L U : ℝ) :
    certified A a b s w L U 0 :=
  ⟨le_rfl,0,1,Or.inl ⟨rfl,rfl⟩,zero_lt_one,(one_mul _).symm⟩

theorem certifiedBound (lu : L ≤ U) (cert : certified A a b s w L U r)
    (h : restored A a b s w L U y) : r ≤ y := by
  obtain ⟨_,d,t,cut,pos,eq⟩ := cert
  exact le_of_mul_le_mul_left (eq.ge.trans ((weighted lu).mp h d t cut)) pos

theorem persist (hw : ∀ i ∈ A, 0 ≤ w i)
    (sub : ∀ d t, F d t → line A a b s w L U d t)
    (h : satisfies F r) (le : r ≤ y) : satisfies F y := by
  intro d t f
  exact (h d t f).trans (mul_le_mul_of_nonneg_left le (positiveRates hw (sub d t f)))

theorem certifiedFit (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (cert : certified A a b s w L U r) (h : restored A a b s w L U r) :
    ∀ v, restored A a b s w L U v ↔ r ≤ v := by
  intro v
  refine ⟨certifiedBound lu cert,fun le => (weighted lu).mpr ?_⟩
  exact persist (L := L) (U := U) hw (fun _ _ f => f) ((weighted lu).mp h) le

theorem batchCertified (hr : 0 ≤ r) (sub : ∀ d t, F d t → line A a b s w L U d t)
    (h : batch F r y) : certified A a b s w L U y := by
  obtain ⟨lt,_,d,t,c,pos,eq⟩ := h
  exact ⟨hr.trans lt.le,d,t,sub _ _ c,pos,eq⟩

theorem batchThreshold (hw : ∀ i ∈ A, 0 ≤ w i)
    (sub : ∀ d t, F d t → line A a b s w L U d t)
    (h : batch F r y) : ∀ v, satisfies F v ↔ y ≤ v := by
  obtain ⟨_,ok,d,t,c,pos,eq⟩ := h
  intro v
  exact ⟨fun g => le_of_mul_le_mul_left (eq.ge.trans (g _ _ c)) pos,persist hw sub ok⟩

/-- A failed batch supplies either its own permanent obstruction or
    a strictly larger radius making all its comparisons hold at once. -/
theorem resolveBatch (hw : ∀ i ∈ A, 0 ≤ w i)
    (sub : ∀ d t, F d t → line A a b s w L U d t)
    (bad : ¬ satisfies F r) :
    (∃ d, F d 0 ∧ 0 < d) ∨ ∃ y, batch F r y := by
  classical
  by_cases fixed : ∃ d, F d 0 ∧ 0 < d
  · exact Or.inl fixed
  have pos : ∀ d t, F d t → t*r < d → 0 < t := by
    intro d t f gt
    rcases (positiveRates hw (sub _ _ f)).eq_or_lt with eq | lt
    · subst t
      rw [zero_mul] at gt
      exact (fixed ⟨d,f,gt⟩).elim
    exact lt
  unfold satisfies at bad
  push_neg at bad
  obtain ⟨d,t,f,gt⟩ := bad
  let T := (candidates A a b s w L U).filter fun p => F p.1 p.2 ∧ p.2*r < p.1
  have valid : (d,t) ∈ T := mem_filter.mpr ⟨covers (sub d t f),f,gt⟩
  obtain ⟨⟨e,v⟩,mem,top⟩ := exists_max_image T (fun p => p.1/p.2) ⟨_,valid⟩
  have m : F e v ∧ v*r < e := (mem_filter.mp mem).2
  have pv := pos e v m.1 m.2
  have up : r < e/v := (lt_div_iff₀ pv).mpr (by rw [mul_comm]; exact m.2)
  refine Or.inr ⟨e/v,up,?_,e,v,m.1,pv,?_⟩
  · intro a' b' g
    rcases le_or_gt a' (b'*r) with le | lt
    · exact le.trans (mul_le_mul_of_nonneg_left up.le (positiveRates hw (sub _ _ g)))
    have h : a'/b' ≤ e/v := top (a',b') (mem_filter.mpr ⟨covers (sub _ _ g),g,lt⟩)
    rw [mul_comm]
    exact (div_le_iff₀ (pos _ _ g lt)).mp h
  rw [mul_comm,div_mul_cancel₀ _ pv.ne']

def ready (A : Finset I) (a b s w : I → ℝ) (L U r : ℝ) : Prop :=
  certified A a b s w L U r ∧ satisfies (endpoints A a b s w L U) r

theorem initialBatch (A : Finset I) (a b s w : I → ℝ) (L U : ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) :
    blocked A a b s w L U ∨
    ∃ r, ready A a b s w L U r ∧ (r = 0 ∨ batch (endpoints A a b s w L U) 0 r) := by
  by_cases e : satisfies (endpoints A a b s w L U) 0
  · exact Or.inr ⟨0,⟨zeroCertified A a b s w L U,e⟩,Or.inl rfl⟩
  rcases resolveBatch hw (fun _ _ h => endpointLine h) e with ⟨d,f,hd⟩ | ⟨r,h⟩
  · exact Or.inl ⟨d,endpointLine f,hd⟩
  exact Or.inr ⟨r,⟨batchCertified le_rfl (fun _ _ z => endpointLine z) h,h.2.1⟩,Or.inr h⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
