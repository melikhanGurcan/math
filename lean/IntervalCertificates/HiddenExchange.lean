import IntervalCertificates.HiddenBalance
import IntervalCertificates.HiddenPrice

namespace IntervalCertificates.Acoustic.Hidden.Residual
open Finset
noncomputable section

/-- Keep two copies of a centre if it occurs in both original families. -/
def centreKey : ℝ ⊕ ℝ → ℝ := Sum.elim id id

theorem markedCount (u v : Finset ℝ) (x ε : ℝ) :
    (stripe centreKey (u.disjSum v) x ε).card =
      (stripe id u x ε).card + (stripe id v x ε).card := by
  have eq : stripe centreKey (u.disjSum v) x ε =
      (stripe id u x ε).disjSum (stripe id v x ε) := by
    ext j
    cases j <;> simp [stripe,centreKey]
  rw [eq,card_disjSum]

theorem imageZero (a : Finset (ℝ ⊕ ℝ)) (x ε : ℝ) :
    (stripe id (a.image centreKey) x ε).card = 0 ↔ (stripe centreKey a x ε).card = 0 := by
  rw [card_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem,eq_empty_iff_forall_notMem]
  constructor
  · intro h j hj
    obtain ⟨m,r⟩ := mem_filter.mp hj
    exact h _ (mem_filter.mpr ⟨mem_image_of_mem _ m,r⟩)
  intro h i hi
  obtain ⟨m,r⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact h _ (mem_filter.mpr ⟨hj,r⟩)

def unpaid (c : Finset ℝ) (x ε : ℝ) : ℕ :=
  if (stripe id c x ε).card = 0 then 1 else 0

theorem exchangePoint {a b : Finset (ℝ ⊕ ℝ)} {u v : Finset ℝ}
    (join : a ∪ b = u.disjSum v) (dj : Disjoint a b) (x ε : ℝ)
    (near : (stripe centreKey a x ε).card ≤ (stripe centreKey b x ε).card + 1 ∧
      (stripe centreKey b x ε).card ≤ (stripe centreKey a x ε).card + 1) :
    unpaid (a.image centreKey) x ε + unpaid (b.image centreKey) x ε ≤
      unpaid u x ε + unpaid v x ε := by
  have dis : Disjoint (stripe centreKey a x ε) (stripe centreKey b x ε) :=
    dj.mono (filter_subset ..) (filter_subset ..)
  have sum := markedCount u v x ε
  rw [← join,show stripe centreKey (a ∪ b) x ε =
    stripe centreKey a x ε ∪ stripe centreKey b x ε from filter_union ..,
    card_union_of_disjoint dis] at sum
  unfold unpaid
  simp only [imageZero]
  split_ifs <;> omega

variable {I : Type} {t : I → ℝ} {ε : ℝ} {s : Finset I} {h k : ℕ}

def unpaidCount (t : I → ℝ) (ε : ℝ) (s : Finset I) (c : Finset ℝ) :=
  ∑ i ∈ s, unpaid c (t i) ε

theorem useFamily (t : I → ℝ) (ε : ℝ) (s : Finset I)
    {c : Finset ℝ} (small : c.card ≤ h) : cost t ε s h ≤ unpaidCount t ε s c := by
  refine bound ⟨s.filter fun i => (stripe id c (t i) ε).card = 0,c,?_,small,?_⟩
  · rw [card_filter]; exact le_rfl
  intro i hi
  by_cases z : (stripe id c (t i) ε).card = 0
  · exact Or.inl (mem_filter.mpr ⟨hi,z⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  exact Or.inr ⟨x,mem_filter.mp hx⟩

theorem optimalFamily (t : I → ℝ) (ε : ℝ) (s : Finset I) (h : ℕ) :
    ∃ c : Finset ℝ, c.card ≤ h ∧ unpaidCount t ε s c ≤ cost t ε s h := by
  obtain ⟨b,c,u,v,w⟩ := attained t ε s h
  refine ⟨c,v,le_trans ?_ u⟩
  unfold unpaidCount unpaid
  rw [← card_filter]
  apply card_le_card
  intro i hi
  obtain ⟨e,z⟩ := mem_filter.mp hi
  rcases w i e with h|⟨x,hx,h⟩
  · exact h
  exact ((Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)) z).elim

/-- Midpoint inequality for arbitrary total budgets at most twice h.
    The two original families may overlap or share centres. -/
theorem exchange (pos : 0 ≤ ε) (t : I → ℝ) (s : Finset I)
    (h k r : ℕ) (size : k + r ≤ 2*h) :
    cost t ε s h + cost t ε s h ≤ cost t ε s k + cost t ε s r := by
  obtain ⟨u,us,hu⟩ := optimalFamily t ε s k
  obtain ⟨v,vs,hv⟩ := optimalFamily t ε s r
  obtain ⟨a,b,join,dj,ca,cb,near⟩ := balance centreKey (u.disjSum v) h
    (by rw [card_disjSum]; omega)
  have x := useFamily t ε s (show (a.image centreKey).card ≤ h from card_image_le.trans ca)
  have y := useFamily t ε s (show (b.image centreKey).card ≤ h from card_image_le.trans cb)
  apply (Nat.add_le_add x y).trans
  apply le_trans _ (Nat.add_le_add hu hv)
  unfold unpaidCount
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => exchangePoint join dj _ _ (near _ _ pos)

end
end IntervalCertificates.Acoustic.Hidden.Residual
