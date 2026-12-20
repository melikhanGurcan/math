import IntervalCertificates.GroupGapHeight

/- Derivation of the two height inequalities from graph optimality. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {E H X Y : Edges} {r t j s d : ℕ}
  {w : Finset ℕ → ℝ} {a C G : ℝ} {V : Finset ℕ}

theorem average (S : Edges) (w : Finset ℕ → ℝ) (room : s ≤ S.card) :
    ∃ Q ⊆ S, Q.card = s ∧ S.card * weight w Q ≤ (s : ℝ) * weight w S := by
  obtain ⟨Q,ok,least⟩ := exists_min_image _ (weight w) (powersetCard_nonempty.mpr room)
  obtain ⟨sub,size⟩ := mem_powersetCard.mp ok
  have one (y) (hy : y ∈ S \ Q) : weight w Q ≤ (Q.card : ℝ)*w y := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    have miss : y ∉ Q.erase x := fun h => n (mem_of_mem_erase h)
    have eq : (insert y (Q.erase x)).card = s := by
      rw [card_insert_of_notMem miss,card_erase_of_mem hx]
      have pos := card_pos.mpr ⟨x,hx⟩
      omega
    have l := least _ (mem_powersetCard.mpr ⟨insert_subset m ((erase_subset x Q).trans sub),eq⟩)
    unfold weight at l
    rw [sum_insert miss,← add_sum_erase _ w hx] at l
    exact le_of_add_le_add_right l
  refine ⟨Q,sub,size,?_⟩
  have le := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,← mul_sum] at le
  have eq := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card sub)
  push_cast at eq
  rw [← size,← eq]
  unfold weight at le ⊢
  rw [← sum_sdiff (f:=w) sub]
  linarith only [le]

theorem common_cost (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (cap : ∀ e ∈ H \ E, w e ≤ C) (step : X.card + d = Y.card) :
    weight w (Y \ X) ≤ (X \ Y).card*C + a*d := by
  have left := mem_options.mp x.1
  have right := mem_options.mp y.1
  have bound : weight w (X \ Y) ≤ (X \ Y).card*C := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    obtain ⟨u,v⟩ := mem_sdiff.mp he
    exact cap e (mem_sdiff.mpr ⟨left.2.1 u,fun h => v (right.1 h)⟩)
  have tie := le_antisymm (x.2 Y y.1) (y.2 X x.1)
  have cut : X \ (X ∩ Y) = X \ Y := by ext; simp
  have cut' : Y \ (X ∩ Y) = Y \ X := by ext; simp
  unfold reduced weight at tie
  rw [← sum_sdiff (f:=w) (show X ∩ Y ⊆ X from inter_subset_left),
      ← sum_sdiff (f:=w) (show X ∩ Y ⊆ Y from inter_subset_right),cut,cut',
      ← step,Nat.cast_add] at tie
  unfold weight at bound ⊢
  linarith only [tie,bound]

theorem extensions (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (cap : ∀ e ∈ H \ E, w e ≤ C)
    (step : X.card + d = Y.card) (inside : s < d)
    (floorCost : ∀ L ∈ options E H r t, X.card+s ≤ L.card →
      G ≤ weight w L - weight w X - a*s) :
    (Y \ X).card * G ≤ (s : ℝ)*(((Y \ X).card : ℝ)-d)*(C-a) := by
  have eq : (Y \ X).card = (X \ Y).card+d := by
    have := difference X Y
    omega
  obtain ⟨Q,sub,size,ineq⟩ := average (Y \ X) w (by omega : s ≤ (Y \ X).card)
  have left := mem_options.mp x.1
  have high : Q ⊆ H := (sub.trans sdiff_subset).trans (mem_options.mp y.1).2.1
  have ok := mem_options.mpr (grow left subset_union_left (union_subset left.2.1 high))
  have sep : Disjoint X Q :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (sub k)).2 h
  have fg := floorCost (X ∪ Q) ok (by rw [card_union_of_disjoint sep,size])
  have wq : weight w (X ∪ Q) = weight w X + weight w Q :=
    sum_union sep
  rw [wq] at fg
  have first := mul_le_mul_of_nonneg_left fg (Nat.cast_nonneg (α:=ℝ) (Y \ X).card)
  have second := mul_le_mul_of_nonneg_left (common_cost x y cap step)
    (Nat.cast_nonneg (α:=ℝ) s)
  rw [eq,Nat.cast_add] at first ineq ⊢
  linarith only [first,ineq,second]

theorem graphHeight (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (adj : ∀ Z, Best (options E H r t) card (weight w) a Z → X.card < Z.card → Y.card ≤ Z.card)
    (cap : ∀ e ∈ H \ E, w e ≤ C) (cp : 0 ≤ C)
    (step : X.card + d = Y.card) (sp : 0 < s) (inside : s < d)
    (floorCost : ∀ L ∈ options E H r t, X.card+s ≤ L.card →
      G ≤ weight w L - weight w X - a*s) :
    let p : ℝ := ((r + (t-2*r) : ℕ) : ℝ)
    (d : ℝ)*(p-s)*G ≤ (p-d)*s*(d-(s : ℝ))*C := by
  have large : G ≤ ((d : ℝ)-s)*a := by
    have tie := le_antisymm (x.2 Y y.1) (y.2 X x.1)
    unfold reduced at tie
    rw [← step,Nat.cast_add] at tie
    linarith only [tie,floorCost Y y.1 (by omega)]
  have ess := necessary x y (by omega) adj
  have inc := strict_cross (mem_options.mp x.1) ess (by omega)
  have gap : d < (Y \ X).card := by
    have strict : (Y ∩ X).card < X.card :=
      card_lt_card ⟨inter_subset_right,fun h => inc (h.trans inter_subset_left)⟩
    have := card_sdiff_add_card_inter Y X
    omega
  exact height (Nat.cast_pos.mpr sp) (Nat.cast_lt.mpr inside)
    (Nat.cast_lt.mpr gap)
    (Nat.cast_le.mpr (new_core sim safe (mem_options.mp x.1) (mem_options.mp y.1) ess))
    cp large (extensions x y cap step inside floorCost)

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
