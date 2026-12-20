import IntervalCertificates.ClockRouteRows

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
open Finset Stair
noncomputable section
open Node
variable {m : ℕ} {i j k p q : Node} {r y : ℝ}

theorem upperTest (hm : 6 ≤ m) (l : s m i < s m j) (h : s m j < s m k)
    (e : due m j ≤ y) (n : 0 ≤ y) :
    upper (a m) (b m) (s m) i j k ≤ rate (s m) (w m) i j k*y := by
  have u := sub_nonneg.mpr l.le
  have v := sub_nonneg.mpr h.le
  have d := sub_nonneg.mpr (l.trans h).le
  unfold upper rate a
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (weights hm j)) d,
    mul_nonneg u (minUpper m k),mul_nonneg v (minUpper m i),
    mul_nonneg (mul_nonneg u (weights hm k)) n, mul_nonneg (mul_nonneg v (weights hm i)) n]

theorem attain (l : s m i < s m j) (h : s m j < s m k)
    (x : point i) (z : point k) (p : 0 < w m j) :
    0 < rate (s m) (w m) i j k ∧
    upper (a m) (b m) (s m) i j k = rate (s m) (w m) i j k * due m j := by
  have xi : b m i = 0 ∧ w m i = 0 := by rcases x with rfl|rfl|rfl <;> simp [b,w]
  have xk : b m k = 0 ∧ w m k = 0 := by rcases z with rfl|rfl|rfl <;> simp [b,w]
  simp only [upper,rate,xi.1,xi.2,xk.1,xk.2,a,mul_zero,add_zero,zero_add,sub_zero]
  exact ⟨mul_pos (sub_pos.mpr (l.trans h)) p, (mul_assoc ..).symm⟩

theorem picked (hi : i ∈ A m) (l : s m i < s m p) (h : s m p < s m q)
    (x : point i) (z : point q) (pos : 0 < w m p) (lt : r < due m p) :
    pick (A m) (a m) (b m) (s m) (w m) r p q = s m p := by
  have a1 := attain l h x z pos
  unfold pick
  rw [if_pos]
  exact ⟨i,hi,l,by rw [a1.2];exact mul_lt_mul_of_pos_left lt a1.1⟩

theorem groupBound (hm : 6 ≤ m) (n : 0 ≤ y)
    (ok : ∀ u ∈ A m, s m u = s m p → due m u ≤ y ∧ b m u = box m) :
    satisfies (family (A m) (a m) (b m) (s m) (w m) (s m p)) y := by
  rintro _ _ ⟨i,hi,j,hj,k,hk,eq,l,h,hd,rfl⟩
  obtain ⟨t,bj⟩ := ok j hj eq
  rcases hd with rfl | rfl
  · exact upperTest hm l h t n
  have u := sub_nonneg.mpr l.le
  have v := sub_nonneg.mpr h.le
  have nn : 0 ≤ rate (s m) (w m) i j k :=
    add_nonneg (add_nonneg (mul_nonneg v (weights hm i))
      (mul_nonneg (sub_nonneg.mpr (l.trans h).le) (weights hm j)))
      (mul_nonneg u (weights hm k))
  refine le_trans ?_ (mul_nonneg nn n)
  unfold lower
  rw [bj]
  linarith only [mul_le_mul_of_nonneg_left (roof hm hi) v,
    mul_le_mul_of_nonneg_left (roof hm hk) u]

theorem groupBatch (hi : i ∈ A m) (hj : j ∈ A m) (hk : k ∈ A m)
    (l : s m i < s m j) (h : s m j < s m k)
    (x : point i) (z : point k) (pos : 0 < w m j)
    (eq : s m j = s m p) (dueEq : due m j = y) (lt : r < y)
    (ok : satisfies (family (A m) (a m) (b m) (s m) (w m) (s m p)) y) :
    batch (family (A m) (a m) (b m) (s m) (w m) (s m p)) r y := by
  obtain ⟨t,e⟩ := attain l h x z pos
  rw [dueEq] at e
  exact ⟨lt,ok,_,_,⟨i,hi,j,hj,k,hk,eq,l,h,Or.inl rfl,rfl⟩,t,e⟩

theorem leftBatch (hm : 6 ≤ m) (hi : i ∈ A m) (l : s m i < s m p)
    (h : s m p < s m q) (x : point i) (z : point q) (pos : 0 < w m p)
    (n : 0 ≤ due m p) (lt : r < due m p)
    (ok : ∀ k ∈ A m, s m q < s m k → due m k ≤ due m p) :
    batch (cuts (A m) (a m) (b m) (s m) (w m) p q) r (due m p) := by
  obtain ⟨t,e⟩ := attain l h x z pos
  refine ⟨lt,?_,_,_,⟨i,hi,Or.inl ⟨l,rfl,rfl⟩⟩,t,e⟩
  rintro _ _ ⟨k,hk,(⟨g,rfl,rfl⟩|⟨g,rfl,rfl⟩)⟩
  · exact upperTest hm g h le_rfl n
  have u := sub_nonneg.mpr h.le
  have v := sub_nonneg.mpr g.le
  have e1 := mul_le_mul_of_nonneg_left (ok k hk g) (weights hm k)
  unfold lower rate a
  linarith only [mul_le_mul_of_nonneg_left e1 u,
    mul_nonneg (sub_nonneg.mpr (h.trans g).le) (minUpper m q),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.trans g).le) (weights hm q)) n]

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair.Centre.Split.Fork
