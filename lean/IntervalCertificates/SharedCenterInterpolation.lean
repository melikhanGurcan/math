import IntervalCertificates.SharedCenterMotion

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
open Finset
noncomputable section

variable {Y J : Type} [DecidableEq Y] [DecidableEq J]
    {a : Finset Y} {b : Finset J} {w : Cell Y J → ℕ} {m : ℕ}

theorem crossColumn (h : 2 ≤ b.card) {x : Cell Y J} (hx : x ∈ a ×ˢ b)
    (miss : ∀ r v, legal b w v → best a b r v ≠ m)
    (r : Finset (Cell Y J)) (lo : best a b r w < m) :
    best a b (insert x r) w < m := by
  have bx := (mem_product.mp hx).2
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < b.card from h) x.2
  let y : Cell Y J := (x.1,j)
  let v := transfer w x y
  let d := w x - 1
  have ok (i : ℕ) (hi : i ≤ d) : legal b w (v i) :=
    preserves bx hj rfl hi
  have base : v 0 = w := by funext z; simp [v,transfer]
  have f (i : ℕ) (hi : i ≤ d) : best a b r (v i) < m := by
    induction i with
    | zero => rwa [base]
    | succ i ih =>
      have e : best a b r (v (i+1)) ≤ best a b r (v i) + 1 :=
        (transferSteps a b r y (hi.trans (Nat.sub_le ..))).1
      have u := miss r _ (ok _ hi)
      have g := ih (by omega)
      omega
  have small : v d x ≤ 1 := by
    have nn : x ≠ y := fun e => ne (congrArg Prod.snd e.symm)
    simp [v,d,transfer,nn]
    omega
  have last : best a b (insert x r) (v d) < m := by
    have u := miss (insert x r) _ (ok _ le_rfl)
    have e := singleStep a b r small
    have g := f d le_rfl
    omega
  have back (i : ℕ) (hi : i ≤ d) (z : best a b (insert x r) (v i) < m) :
      best a b (insert x r) (v 0) < m := by
    induction i with
    | zero => exact z
    | succ i ih =>
      have e : best a b (insert x r) (v i) ≤ best a b (insert x r) (v (i+1)) + 1 :=
        (transferSteps a b (insert x r) y (hi.trans (Nat.sub_le ..))).2
      have u := miss (insert x r) _ (ok i (by omega))
      exact ih (by omega) (by omega)
  simpa [base] using back d le_rfl last

/-- No assumption on the widths. A second column suffices to visit
    all scores between the private and aligned endpoints, preserving
    every row sum and each originally nonempty cell. -/
theorem interpolate (h : 2 ≤ b.card) (lo : best a b ∅ w ≤ m)
    (hi : m ≤ best a b (a ×ˢ b) w) :
    ∃ r v, legal b w v ∧ best a b r v = m := by
  by_contra e
  have miss : ∀ r v, legal b w v → best a b r v ≠ m :=
    fun r v hv hm => e ⟨r,v,hv,hm⟩
  have start := miss ∅ w ⟨fun _ => rfl,fun _ => id⟩
  have low (r : Finset (Cell Y J)) (sub : r ⊆ a ×ˢ b) : best a b r w < m := by
    induction r using Finset.induction_on with
    | empty => omega
    | @insert x r _ ih =>
      obtain ⟨hx,s⟩ := insert_subset_iff.mp sub
      exact crossColumn h hx miss r (ih s)
  exact Nat.not_lt_of_le hi (low _ Subset.rfl)

theorem privateUpper {k : ℕ} (bal : Balanced a b w k) :
    best a b ∅ w ≤ b.card*k + min b.card (excess a b w k) := by
  apply Finset.sup_le
  intro T ht
  have inj : Set.InjOn (site (∅ : Finset (Cell Y J)))
      (visible (a ×ˢ b) ∅ T) := by
    rintro ⟨i,j⟩ _ ⟨p,q⟩ _ h
    simpa [site] using h
  have sub : (visible (a ×ˢ b) ∅ T).image (site ∅) ⊆ T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2
  apply balancedUpper a b w bal (filter_subset ..)
  exact (card_image_of_injOn inj).symm.le.trans
    ((card_le_card sub).trans (mem_filter.mp ht).2)

theorem alignedLower (a : Finset Y) (b : Finset J) (w : Cell Y J → ℕ) :
    (∑ i ∈ a, total b w i) ≤ best a b (a ×ˢ b) w := by
  let T : Finset (Loc Y J) := {none} ×ˢ b
  have ok : T ∈ choices a b := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by simp [T]⟩
    intro z hz
    obtain ⟨u,v⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_insert.mpr (Or.inl (mem_singleton.mp u)),v⟩
  have all : visible (a ×ˢ b) (a ×ˢ b) T = a ×ˢ b := by
    apply filter_true_of_mem
    intro z hz
    simp only [site,hz,if_true,T,mem_product,mem_singleton,true_and]
    exact (mem_product.mp hz).2
  apply le_trans _ (le_sup (f := score (a ×ˢ b) (a ×ˢ b) w) ok)
  rw [score,all,sum_product]
  exact le_rfl

theorem filled {k : ℕ} (h : 2 ≤ b.card) (bal : Balanced a b w k)
    (lo : b.card*k + min b.card (excess a b w k) ≤ m)
    (hi : m ≤ ∑ i ∈ a, total b w i) :
    ∃ r v, legal b w v ∧ best a b r v = m :=
  interpolate h ((privateUpper bal).trans lo) (hi.trans (alignedLower ..))

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Stations
