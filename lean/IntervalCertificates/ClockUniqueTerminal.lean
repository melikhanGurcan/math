import IntervalCertificates.ClockUniqueLower

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Lower.Terminal
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r x y v t : ℝ} {p q : I}

-- Every feasible clock at the landing radius must keep the original pair tight.
theorem land (h : activePair A a b s w L r x p q)
    (j : batch (cuts A a b s w p q) r y) (f : restored A a b s w L U y) :
    ∃ z, activePair A a b s w L y z p q := by
  obtain ⟨hp,hq,_,pq,_⟩ := h
  obtain ⟨_,c,z,lc,_,fit⟩ := f
  have ok : ∀ i ∈ A, ∀ k ∈ A,
      a i - w i*y + s i*c ≤ b k + w k*y + s k*c :=
    fun i hi k hk => (fit i hi).1.trans (fit k hk).2
  have meet : tight (fun i => a i-w i*y) (fun i => b i+w i*y) s p q c := by
    refine ⟨pq, le_antisymm (ok p hp q hq) ?_⟩
    obtain ⟨_,_,d,u,⟨i,hi,(⟨ip,rfl,rfl⟩|⟨qi,rfl,rfl⟩)⟩,_,e⟩ := j
    · unfold upper rate at e
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ip)
      linarith only [e,mul_le_mul_of_nonneg_left (ok p hp i hi) (sub_nonneg.mpr pq.le)]
    · unfold lower rate at e
      apply le_of_mul_le_mul_left _ (sub_pos.mpr qi)
      linarith only [e,mul_le_mul_of_nonneg_left (ok i hi q hq) (sub_nonneg.mpr pq.le)]
  exact ⟨c,hp,hq,⟨lc,fun i hi k hk _ => ok i hi k hk,Or.inr ⟨p,hp,q,hq,meet⟩⟩,meet⟩

theorem interpolate {z : ℝ} (h : activePair A a b s w L r x p q)
    (l : activePair A a b s w L y z p q) (rv : r ≤ v) (vy : v < y) :
    ∃ c, activePair A a b s w L v c p q := by
  obtain ⟨hp,hq,⟨lx,u,_⟩,pq,ex⟩ := h
  obtain ⟨_,_,⟨lz,wz,_⟩,_,ez⟩ := l
  have den := sub_pos.mpr (rv.trans_lt vy)
  let c := ((y-v)*x + (v-r)*z)/(y-r)
  have eq : c*(y-r) = (y-v)*x + (v-r)*z := div_mul_cancel₀ _ den.ne'
  have low : L ≤ c := by
    apply le_of_mul_le_mul_right _ den
    linarith only [eq,mul_le_mul_of_nonneg_left lx (sub_nonneg.mpr vy.le),
      mul_le_mul_of_nonneg_left lz (sub_nonneg.mpr rv)]
  have meet : tight (fun i => a i-w i*v) (fun i => b i+w i*v) s p q c := by
    refine ⟨pq,mul_right_cancel₀ den.ne' ?_⟩
    linarith only [congrArg (fun t => (y-v)*t) ex,congrArg (fun t => (v-r)*t) ez,
      congrArg (fun t => s p*t) eq,congrArg (fun t => s q*t) eq]
  refine ⟨c,hp,hq,⟨low,?_,Or.inr ⟨p,hp,q,hq,meet⟩⟩,meet⟩
  intro i hi k hk ik
  apply le_of_mul_le_mul_right _ den
  linarith only [mul_le_mul_of_nonneg_left (u i hi k hk ik) (sub_nonneg.mpr vy.le),
    mul_le_mul_of_nonneg_left (wz i hi k hk ik) (sub_nonneg.mpr rv),
    congrArg (fun t => s i*t) eq,congrArg (fun t => s k*t) eq]

theorem finish (h : move .pair A a b s w L r y) (f : restored A a b s w L U y)
    (rv : r ≤ v) (vy : v < y) :
    move .pair A a b s w L v y ∧ move .both A a b s w L v y := by
  obtain ⟨x,p,q,h,bch⟩ := h
  obtain ⟨z,hz⟩ := land h bch f
  obtain ⟨c,hc⟩ := interpolate h hz rv vy
  have b' : batch (cuts A a b s w p q) v y := ⟨vy,bch.2⟩
  have lu : L ≤ U := by
    obtain ⟨_,_,_,lo,up,_⟩ := f
    exact lo.trans up
  exact ⟨⟨c,p,q,hc,b'⟩,⟨c,p,q,hc,combineLeft b'
    (fun d t g => (weighted lu).mp f d t (familyLine g))⟩⟩

theorem forced (h : move .pair A a b s w L r y) (f : restored A a b s w L U y)
    (rv : r ≤ v) (vy : v < y) (u : unique A a b s w L) :
    forcedMove .both A a b s w L v y := by
  have m := (finish h f rv vy).2
  exact ⟨m,fun z j => le_antisymm (larger u m j) (larger u j m)⟩


theorem same {R : Rule} (u : unique A a b s w L)
    (m : move .both A a b s w L r t)
    (h : move R A a b s w L r x) (j : move R A a b s w L r v) : x = v := by
  obtain ⟨l,i,k,g,e⟩ := h
  obtain ⟨b',j,n,g',e'⟩ := j
  obtain ⟨rfl,rfl⟩ := u _ _ m _ _ _ _ _ _ g g'
  exact uniqueBatch e' e

/-- Strict interleaving when the combined rule takes four updates and the
    two individual rules take three each, with a common start and fit. -/
theorem interleave {p₁ p₂ g₁ g₂ c₁ c₂ c₃ : ℝ} (u : unique A a b s w L)
    (f : restored A a b s w L U y)
    (p1 : move .pair A a b s w L r p₁) (p2 : move .pair A a b s w L p₁ p₂)
    (p3 : move .pair A a b s w L p₂ y)
    (g1 : move .group A a b s w L r g₁) (g2 : move .group A a b s w L g₁ g₂)
    (g3 : move .group A a b s w L g₂ y)
    (c1 : move .both A a b s w L r c₁) (c2 : move .both A a b s w L c₁ c₂)
    (c3 : move .both A a b s w L c₂ c₃) (c4 : move .both A a b s w L c₃ y) :
    p₁ < g₁ ∧ g₁ = c₁ ∧ c₁ < g₂ ∧ g₂ < c₂ ∧ c₂ < p₂ ∧ p₂ < y := by
  have h : c₂ < p₂ := by
    by_contra! le
    have he := (forced p3 f le ((rises c3).trans (rises c4)) u).2 _ c3
    exact (rises c4).ne he
  have lt : p₁ < c₁ := by
    apply lt_of_le_of_ne (larger u c1 p1)
    intro eq
    subst p₁
    exact h.not_ge (larger u c2 p2)
  have eq : g₁ = c₁ := by
    rcases chosen c1 with e|e
    · exact (lt.ne (same u c1 p1 e)).elim
    exact same u c1 g1 e
  subst g₁
  have lt' : g₂ < c₂ := by
    apply lt_of_le_of_ne (larger u c2 g2)
    intro eq
    subst g₂
    exact (rises c4).not_ge (larger u c3 g3)
  exact ⟨lt,rfl,rises g2,lt',h,rises p3⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Lower.Terminal
