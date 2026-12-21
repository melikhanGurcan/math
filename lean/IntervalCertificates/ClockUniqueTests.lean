import IntervalCertificates.ClockUniqueRows

/- Integer tests for a forced choice. The maximum test needs one
   attaining comparison and an upper bound on every comparison. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
open Finset
noncomputable section

def top (i j k : I) : ℤ :=
  (slope k-slope i)*lo j - (slope k-slope j)*hi i - (slope j-slope i)*hi k
def bot (i j k : I) : ℤ :=
  (slope k-slope j)*lo i + (slope j-slope i)*lo k - (slope k-slope i)*hi j
def den (i j k : I) : ℤ :=
  (slope k-slope j)*wt i + (slope k-slope i)*wt j + (slope j-slope i)*wt k

variable {i j k p q : I} {r x y : ℤ}

theorem left (h : slope i < slope p ∧ den i p q*r < top i p q) :
    pick A a b s w r p q = s p := by
  unfold pick
  apply if_pos
  refine ⟨i,mem i,?_⟩
  unfold upper rate s a b w
  rw [gt_iff_lt]
  unfold top den at h
  exact_mod_cast h

theorem none (h : ∀ u, ¬ (slope u < slope p)) :
    pick A a b s w r p q = s q := by
  unfold pick
  apply if_neg
  rintro ⟨u,_,lt,_⟩
  apply h u
  unfold s at lt
  exact_mod_cast lt

theorem cutPass
    (ok : ∀ u, (slope u < slope p → top u p q ≤ den u p q*y) ∧
      (slope q < slope u → bot p q u ≤ den p q u*y)) :
    satisfies (cuts A a b s w p q) y := by
  rintro _ _ ⟨u,_,(⟨lt,rfl,rfl⟩ | ⟨lt,rfl,rfl⟩)⟩
  · unfold s at lt
    have z := (ok u).1 (by exact_mod_cast lt)
    unfold top den at z
    unfold upper rate s a b w
    exact_mod_cast z
  unfold s at lt
  have z := (ok u).2 (by exact_mod_cast lt)
  unfold bot den at z
  unfold lower rate s a b w
  exact_mod_cast z

theorem groupPass
    (ok : ∀ i k : I, slope i < slope j → slope j < slope k →
      top i j k ≤ den i j k*y ∧ bot i j k ≤ den i j k*y) :
    satisfies (family A a b s w (s j)) y := by
  rintro _ _ ⟨i,_,v,_,k,_,e,lt,gt,alt,rfl⟩
  obtain rfl := distinct e
  unfold s at lt gt
  have z := ok i k (by exact_mod_cast lt) (by exact_mod_cast gt)
  unfold top bot den at z
  rcases alt with rfl | rfl
  · unfold upper rate s a b w
    exact_mod_cast z.1
  unfold lower rate s a b w
  exact_mod_cast z.2

theorem viaTop (lt : r < y)
    (ok : satisfies (cuts A a b s w p q) y)
    (h : slope i < slope p ∧ 0 < den i p q ∧ top i p q = den i p q*y) :
    batch (cuts A a b s w p q) r y := by
  refine ⟨by exact_mod_cast lt,ok,_,_,⟨i,mem i,Or.inl ⟨?_,rfl,rfl⟩⟩,?_⟩
  · unfold s
    exact_mod_cast h.1
  unfold top den at h
  unfold upper rate s a b w
  exact_mod_cast h.2

theorem viaBot (lt : r < y)
    (ok : satisfies (cuts A a b s w p q) y)
    (h : slope q < slope k ∧ 0 < den p q k ∧ bot p q k = den p q k*y) :
    batch (cuts A a b s w p q) r y := by
  refine ⟨by exact_mod_cast lt,ok,_,_,⟨k,mem k,Or.inr ⟨?_,rfl,rfl⟩⟩,?_⟩
  · unfold s
    exact_mod_cast h.1
  unfold bot den at h
  unfold lower rate s a b w
  exact_mod_cast h.2

theorem viaGroup (lt : r < y)
    (ok : satisfies (family A a b s w (s j)) y)
    (h : slope i < slope j ∧ slope j < slope k ∧
      0 < den i j k ∧ top i j k = den i j k*y) :
    batch (family A a b s w (s j)) r y := by
  refine ⟨by exact_mod_cast lt,ok,_,_,
    ⟨i,mem i,j,mem j,k,mem k,rfl,?_,?_,Or.inl rfl,rfl⟩,?_⟩
  · unfold s
    exact_mod_cast h.1
  · unfold s
    exact_mod_cast h.2.1
  unfold top den at h
  unfold upper rate s a b w
  exact_mod_cast h.2.2

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Distinct
