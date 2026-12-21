import IntervalCertificates.GroupGapPrice

/- Height at a prescribed floor. The split price is the cost of an
   actual edge, even if some optional costs are negative. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Integral
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

def OrderPrice (S : Edges) (w : Finset ℕ → ℝ) (s : ℕ) (u : ℝ) : Prop :=
  ∃ Q ⊆ S, Q.card = s ∧ (∀ e ∈ Q, w e ≤ u) ∧ (∀ e ∈ S \ Q, u ≤ w e)

theorem monotonePrice {S : Edges} {w : Finset ℕ → ℝ} {s k : ℕ} {u v : ℝ}
    (lo : OrderPrice S w s u) (hi : OrderPrice S w k v) (lt : s < k) : u ≤ v := by
  obtain ⟨Q,_,sq,_,tail⟩ := lo
  obtain ⟨R,sub,rk,head,_⟩ := hi
  have ne : ¬ R ⊆ Q := fun h => (not_le_of_gt lt) (rk ▸ sq ▸ card_le_card h)
  obtain ⟨e,he,miss⟩ := not_subset.mp ne
  exact (tail e (mem_sdiff.mpr ⟨sub he,miss⟩)).trans (head e he)

theorem split (S : Edges) (w : Finset ℕ → ℝ) {s : ℕ}
    (pos : 0 < s) (room : s ≤ S.card) :
    ∃ Q ⊆ S, Q.card = s ∧ ∃ e ∈ S,
      weight w Q ≤ (s : ℝ)*w e ∧
      weight w Q + ((S.card : ℝ) - s)*w e ≤ weight w S ∧ OrderPrice S w s (w e) := by
  obtain ⟨Q,ok,least⟩ := exists_min_image _ (weight w) (powersetCard_nonempty.mpr room)
  obtain ⟨sub,size⟩ := mem_powersetCard.mp ok
  obtain ⟨e,he,top⟩ := exists_max_image Q w (card_pos.mp (by omega))
  refine ⟨Q,sub,size,e,sub he,?_,?_⟩
  · have h := sum_le_card_nsmul Q w (w e) top
    rw [nsmul_eq_mul,size] at h
    exact h
  have lower (y) (hy : y ∈ S \ Q) : w e ≤ w y := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    have miss : y ∉ Q.erase e := fun h => n (mem_of_mem_erase h)
    have eq : (insert y (Q.erase e)).card = s := by
      rw [card_insert_of_notMem miss,card_erase_of_mem he]
      omega
    have l := least _ (mem_powersetCard.mpr ⟨insert_subset m ((erase_subset e Q).trans sub),eq⟩)
    unfold weight at l
    rw [sum_insert miss,← add_sum_erase _ w he] at l
    exact le_of_add_le_add_right l
  refine ⟨?_,Q,sub,size,top,lower⟩
  have le := sum_le_sum lower
  rw [sum_const,nsmul_eq_mul] at le
  have eq := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card sub)
  rw [size] at eq
  push_cast at eq
  unfold weight
  rw [← sum_sdiff (f:=w) sub,← eq,add_sub_cancel_right,add_comm]
  exact add_le_add_right le _

theorem twoBounds {b d s a C G p u W : ℝ}
    (ls : 0 < s) (sm : s < d) (bp : b ≤ p) (uc : u ≤ C)
    (small : G ≤ W-a*s) (large : G ≤ (d-s)*a)
    (low : W ≤ s*u) (high : W + (b-s)*u ≤ (b-d)*C + a*d) :
    let h := min ((d-s)*u) ((p-d)*(C-u))
    d*G ≤ s*h ∧ G ≤ s*(u-a) ∧ G+(d-s)*(u-a) ≤ h := by
  have left : G ≤ s*(u-a) := by linarith only [small,low]
  have right : G+(d-s)*(u-a) ≤ min ((d-s)*u) ((p-d)*(C-u)) := by
    refine le_min (by linarith only [large]) ?_
    linarith only [small,high,mul_nonneg (sub_nonneg.mpr bp) (sub_nonneg.mpr uc)]
  refine ⟨?_,left,right⟩
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr sm.le),
    mul_le_mul_of_nonneg_left right ls.le]

variable {E H X Y : Edges} {r t s d : ℕ}
  {w : Finset ℕ → ℝ} {a G : ℝ} {C : ℤ} {V : Finset ℕ}

/-- A positive gap forces an interior integral price witness.
    The floor inequality is relative to the lower supporting option. -/
theorem graphBound (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (adj : ∀ Z, Best (options E H r t) card (weight w) a Z → X.card < Z.card → Y.card ≤ Z.card)
    (cap : ∀ e ∈ H \ E, ∃ u : ℤ, u ≤ C ∧ w e = (u : ℝ))
    (step : X.card + d = Y.card) (sp : 0 < s) (inside : s < d) (gp : 0 < G)
    (floorCost : ∀ L ∈ options E H r t, X.card+s ≤ L.card →
      G ≤ weight w L - weight w X - a*s) :
    let p : ℝ := ((r + (t-2*r) : ℕ) : ℝ)
    ∃ u : ℤ, 0 < u ∧ u < C ∧
      let h := min (((d : ℝ)-s)*u) ((p-d)*(C-(u : ℝ)))
      (d : ℝ)*G ≤ s*h ∧ G ≤ s*(u-a) ∧ G+((d : ℝ)-s)*(u-a) ≤ h ∧
        OrderPrice (Y \ X) w s (u : ℝ) := by
  have large : G ≤ ((d : ℝ)-s)*a := by
    have tie := le_antisymm (x.2 Y y.1) (y.2 X x.1)
    unfold reduced at tie
    rw [← step,Nat.cast_add] at tie
    linarith only [tie,floorCost Y y.1 (by omega)]
  have ess := necessary x y (by omega) adj
  have left := mem_options.mp x.1
  have right := mem_options.mp y.1
  have bp := new_core sim safe left right ess
  have eq : (Y \ X).card = (X \ Y).card+d := by
    have := difference X Y
    omega
  obtain ⟨Q,sub,size,e,he,low,high,ord⟩ := split (Y \ X) w sp (by omega)
  have qh : Q ⊆ H := (sub.trans sdiff_subset).trans right.2.1
  have ok := mem_options.mpr (grow left subset_union_left (union_subset left.2.1 qh))
  have sep : Disjoint X Q :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (sub k)).2 h
  have fg := floorCost (X ∪ Q) ok (by rw [card_union_of_disjoint sep,size])
  have wq : weight w (X ∪ Q) = weight w X + weight w Q := sum_union sep
  rw [wq,add_sub_cancel_left] at fg
  have cp : ∀ f ∈ H \ E, w f ≤ (C : ℝ) := by
    intro f hf
    obtain ⟨u,h,hu⟩ := cap f hf
    rw [hu]
    exact Int.cast_le.mpr h
  have upper := high.trans (common_cost x y cp step)
  have diff : ((Y \ X).card : ℝ)-d = (X \ Y).card := by
    rw [eq,Nat.cast_add,add_sub_cancel_right]
  rw [← diff] at upper
  obtain ⟨inY,outX⟩ := mem_sdiff.mp he
  have opt := mem_sdiff.mpr ⟨right.2.1 inY,fun h => outX (left.1 h)⟩
  have h := twoBounds (Nat.cast_pos.mpr sp) (Nat.cast_lt.mpr inside)
    (Nat.cast_le.mpr bp) (cp e opt) fg large low upper
  obtain ⟨u,uc,wu⟩ := cap e opt
  rw [wu] at h ord
  have pos := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (sp.trans inside)) gp) h.1
  have m := pos_of_mul_pos_right pos (Nat.cast_nonneg s)
  obtain ⟨l,rh⟩ := lt_min_iff.mp m
  have up := pos_of_mul_pos_right l (sub_nonneg.mpr (Nat.cast_le.mpr inside.le))
  have ne : u ≠ C := by
    intro heq
    rw [heq,sub_self,mul_zero] at rh
    exact lt_irrefl _ rh
  exact ⟨u,Int.cast_pos.mp up,lt_of_le_of_ne uc ne,h.1,h.2.1,h.2.2,ord⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Integral
