import IntervalCertificates.ClockSplitBound

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Lower
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r y t : ℝ}
variable {R : Rule} {k n p g c : ℕ}

/-- Uniqueness is required only at radii where the union actually admits
    a jump. Ties at a final fit are immaterial. -/
def unique (A : Finset I) (a b s w : I → ℝ) (L : ℝ) : Prop :=
  ∀ r t, move .both A a b s w L r t →
    ∀ x i j z u v, activePair A a b s w L r x i j →
      activePair A a b s w L r z u v → i = u ∧ j = v

theorem chosen (h : move .both A a b s w L r t) :
    move .pair A a b s w L r t ∨ move .group A a b s w L r t := by
  obtain ⟨x,i,j,act,lt,ok,d,v,(f|f),pos,e⟩ := h
  · exact Or.inl ⟨x,i,j,act,lt,fun d u z => ok d u (Or.inl z),d,v,f,pos,e⟩
  exact Or.inr ⟨x,i,j,act,lt,fun d u z => ok d u (Or.inr z),d,v,f,pos,e⟩

theorem larger (u : unique A a b s w L)
    (h : move .both A a b s w L r t) (bch : move R A a b s w L r y) : y ≤ t := by
  have same := u _ _ h
  obtain ⟨x,i,j,act,_,ok,_⟩ := h
  obtain ⟨z,f,l,act',_,_,d,v,g,pos,e⟩ := bch
  obtain ⟨rfl,rfl⟩ := same _ _ _ _ _ _ act act'
  apply le_of_mul_le_mul_left _ pos
  rw [← e]
  apply ok
  cases R with
  | pair => exact Or.inl g
  | group => exact Or.inr g
  | both => exact g

theorem lengthPos (h : route (move R A a b s w L) (n+1) r y) : r < y := by
  change ∃ t, move R A a b s w L r t ∧ route (move R A a b s w L) n t y at h
  obtain ⟨t,f,g⟩ := h
  exact (rises f).trans_le (growth g)

/-- Once the first step is shared, a separate path of length at most
    two cannot be strictly shorter than the combined one. -/
theorem shared (u : unique A a b s w L) (first : move R A a b s w L r t)
    (tail : route (move .both A a b s w L) n t y)
    (path : route (move R A a b s w L) k r y)
    (lt : k < n+1) (short : k ≤ 2) (same : ∀ z, move R A a b s w L r z → z = t) :
    False := by
  cases k with
  | zero =>
    change r = y at path
    exact (rises first).not_ge ((growth tail).trans_eq path.symm)
  | succ k =>
    change ∃ z, move R A a b s w L r z ∧ route (move R A a b s w L) k z y at path
    obtain ⟨z,f,g⟩ := path
    obtain rfl := same z f
    cases k with
    | zero =>
      change z = y at g
      cases n with
      | zero => omega
      | succ n => exact (lengthPos tail).ne g
    | succ k =>
      obtain rfl : k = 0 := by omega
      obtain ⟨w',fw,gw⟩ := g
      change w' = y at gw
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
      change ∃ a', move .both A a b s w L z a' ∧ route (move .both A a b s w L) (m+1) a' y at tail
      obtain ⟨a',fa,ga⟩ := tail
      exact (lengthPos ga).not_ge (gw ▸ larger u fa fw)

theorem strictLoss (u : unique A a b s w L)
    (hp : route (move .pair A a b s w L) p r y)
    (hg : route (move .group A a b s w L) g r y)
    (hc : route (move .both A a b s w L) c r y)
    (lp : p < c) (lg : g < c) : 4 ≤ c := by
  cases c with
  | zero => omega
  | succ n =>
    by_contra! small
    change ∃ t, move .both A a b s w L r t ∧ route (move .both A a b s w L) n t y at hc
    obtain ⟨t,f,tail⟩ := hc
    have one : ∀ R z, move R A a b s w L r t → move R A a b s w L r z → z = t := by
      rintro R z ⟨x,i,j,a₁,b₁⟩ ⟨v,l,k,a₂,b₂⟩
      obtain ⟨rfl,rfl⟩ := u _ _ f _ _ _ _ _ _ a₁ a₂
      exact uniqueBatch b₁ b₂
    rcases chosen f with h|h
    · exact shared u h tail hp lp (by omega) (fun z => one _ z h)
    exact shared u h tail hg lg (by omega) (fun z => one _ z h)

theorem sixSlopes (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i)
    (start : ready A a b s w L U r) (u : unique A a b s w L)
    (hp : route (move .pair A a b s w L) p r y)
    (hg : route (move .group A a b s w L) g r y)
    (hc : route (move .both A a b s w L) c r y)
    (lp : p < c) (lg : g < c) : 6 ≤ (A.image s).card := by
  have h := strictLoss u hp hg hc lp lg
  have lim := (bound lu hw start hc).1
  unfold budget at lim
  omega

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Lower
