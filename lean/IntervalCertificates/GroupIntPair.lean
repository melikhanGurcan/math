import IntervalCertificates.GroupIntJoint

/- From two extremal floor costs on the same graph to the simultaneous
   price criterion. All integers are tested in Peak. Values outside
   the allowed interval have nonpositive comparison height. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.PricePair
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {E H X Y : Edges} {r t s k d : ℕ}
  {w : Finset ℕ → ℝ} {a : ℝ} {C : ℤ} {V : Finset ℕ}

def Peak (E H X : Edges) (r t s d : ℕ) (w : Finset ℕ → ℝ) (a : ℝ) (C : ℤ) : Prop :=
  let p : ℝ := ((r + (t-2*r) : ℕ) : ℝ)
  ∃ G : ℝ, 0 < G ∧
    (∀ L ∈ options E H r t, X.card+s ≤ L.card → G ≤ weight w L - weight w X - a*s) ∧
    (∀ z : ℤ, (s : ℝ)*min (((d : ℝ)-s)*z) ((p-d)*(C-(z : ℝ))) ≤ d*G)

theorem peakPrice (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (adj : ∀ Z, Best (options E H r t) card (weight w) a Z → X.card < Z.card → Y.card ≤ Z.card)
    (cap : ∀ e ∈ H \ E, ∃ u : ℤ, u ≤ C ∧ w e = (u : ℝ))
    (step : X.card + d = Y.card) (sp : 0 < s) (inside : s < d)
    (peak : Peak E H X r t s d w a C) :
    let p : ℝ := ((r + (t-2*r) : ℕ) : ℝ)
    ∃ u : ℤ, 0 < u ∧ u < C ∧ Integral.OrderPrice (Y \ X) w s (u : ℝ) ∧
      (d : ℝ)*(u-a) = min (((d : ℝ)-s)*u) ((p-d)*(C-(u : ℝ))) ∧
      ∀ z : ℤ, min (((d : ℝ)-s)*z) ((p-d)*(C-(z : ℝ))) ≤
        min (((d : ℝ)-s)*u) ((p-d)*(C-(u : ℝ))) := by
  obtain ⟨G,gp,lower,upper⟩ := peak
  obtain ⟨u,up,uc,bnd,small,large,ord⟩ :=
    Integral.graphBound sim safe x y adj cap step sp inside gp lower
  have pos : (0 : ℝ) < s := Nat.cast_pos.mpr sp
  exact ⟨u,up,uc,ord,Joint.tight pos (Nat.cast_lt.mpr inside) small large
    (le_antisymm bnd (upper u)),fun z => le_of_mul_le_mul_left ((upper z).trans bnd) pos⟩

theorem graphPair (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (x : Best (options E H r t) card (weight w) a X)
    (y : Best (options E H r t) card (weight w) a Y)
    (adj : ∀ Z, Best (options E H r t) card (weight w) a Z → X.card < Z.card → Y.card ≤ Z.card)
    (cap : ∀ e ∈ H \ E, ∃ u : ℤ, u ≤ C ∧ w e = (u : ℝ))
    (step : X.card + d = Y.card) (sp : 0 < s) (sk : s < k) (kd : k < d)
    (room : d < r + (t-2*r)) (first : Peak E H X r t s d w a C)
    (last : Peak E H X r t k d w a C) :
    let p : ℤ := ((r + (t-2*r) : ℕ) : ℤ)
    ∃ u : ℤ, 0 < u ∧ u < C ∧
      ((d : ℤ)-s)*(u-1) ≤ (p-d)*(C-u) ∧ (p-d)*(C-u) ≤ ((d : ℤ)-k)*u := by
  obtain ⟨u,up,uc,ord,f,prev⟩ := peakPrice sim safe x y adj cap step sp (sk.trans kd) first
  obtain ⟨v,_,_,ord',l,_⟩ := peakPrice sim safe x y adj cap step (sp.trans sk) kd last
  have cmp := prev (u-1)
  rw [Int.cast_sub,Int.cast_one] at cmp
  have both := Joint.necessary (Nat.cast_pos.mpr sp) (Nat.cast_lt.mpr sk)
    (Nat.cast_lt.mpr kd) (sub_pos.mpr (Nat.cast_lt.mpr room)) (Int.cast_pos.mpr up)
    (Integral.monotonePrice ord ord' sk) f l cmp
  refine ⟨u,up,uc,?_,?_⟩
  · exact_mod_cast both.2.1
  exact_mod_cast both.2.2

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.PricePair
