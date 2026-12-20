import IntervalCertificates.PairedEndpointLower

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- Tangent and fractional cells with an arbitrary anchor.
   No positivity condition on the tangents themselves is needed. -/

variable {T : Finset ℝ} {t c l u : ℝ}

theorem tangentOne (x : ℝ) : val (tangent 1) x = x := by
  rw [atTangent]
  ring

theorem tangentAnchor (c : ℝ) (a : 1 ≤ l) (ord : l ≤ u)
    (left : c ≤ val (tangent t) l) (right : c ≤ val (tangent t) u) :
    Checked (fun r => (val (tangent t) r - c*val unitLine r)*(r-1)) l u := by
  let q : Line := ⟨(tangent t).c-c,(tangent t).d⟩
  have e (r : ℝ) : val (tangent t) r - c*val unitLine r = val q r := by
    dsimp [q,val,unitLine]; ring
  have p := shiftProduct q a (a.trans ord)
    (by rw [← e]; simpa [unitLine,val] using sub_nonneg.mpr left)
    (by rw [← e]; simpa [unitLine,val] using sub_nonneg.mpr right)
  simp_rw [e]
  exact p

theorem tangentCell (hi : t < 2) (a : 1 ≤ l) (ord : l ≤ u)
    (own : t ≤ l ∨ u ≤ t) (side : ∀ i ∈ T, i ≤ l ∨ u ≤ i)
    (left : Dominates T t l) (right : Dominates T t u)
    (p : c ≤ val (tangent t) l) (q : c ≤ val (tangent t) u) :
    Cell c T true l u := by
  refine ⟨unitLine,tangent t,fun _ => rfl,by simp [unitLine,val],by simp [unitLine,val],
    ?_,?_,tangentAnchor c a ord p q⟩
  · rw [show upperCost unitLine (tangent t) = squareCost t from funext (topSquare hi)]
    exact checkedSquare ord own
  intro i mi
  let d : Line := ⟨(tangent t).c-(tangent i).c,(tangent t).d-(tangent i).d⟩
  have e (r : ℝ) : val d r = val (tangent t) r - val (tangent i) r := by dsimp [d,val]; ring
  have w := shiftProduct d a (a.trans ord) (by rw [e]; exact sub_nonneg.mpr (left i mi))
    (by rw [e]; exact sub_nonneg.mpr (right i mi))
  rw [show lowerCost unitLine (tangent t) i =
    (fun r => squareCost i r + val d r * (r-1)) from funext fun r => by rw [bottomSquare,e]]
  exact checkedAdd (checkedSquare ord (side i mi)) w

theorem fractionCell (valid : Interior T) (ok : c ≤ 1)
    (a : 1 ≤ l) (ord : l ≤ u) (h : u < 2)
    (side : ∀ i ∈ T, i ≤ l ∨ u ≤ i) : Cell c T false l u := by
  let D : Line := ⟨2,-1⟩
  let p : Line := ⟨1-2*c,c⟩
  have e (x : ℝ) : val D x = 2-x := by dsimp [D,val]; ring
  have eq (x : ℝ) : val unitLine x - c*val D x = val p x := by
    dsimp [D,val,p,unitLine]; ring
  have pos (x : ℝ) (b : 1 ≤ x) (d : x ≤ u) : 0 ≤ val p x := by
    rw [← eq,e]
    dsimp [unitLine,val]
    linarith [mul_nonneg (sub_nonneg.mpr ok) (sub_nonneg.mpr (d.trans h.le))]
  refine ⟨D,unitLine,by simp,by rw [e]; linarith,by rw [e]; linarith,
    ⟨0,0,0,by simp [Bern,quad,middle],fun r => ?_⟩,?_,?_⟩
  · dsimp [quad,upperCost,D,val,unitLine]; ring
  · intro t m
    have f : lowerCost D unitLine t = squareCost t := by
      funext r
      unfold lowerCost squareCost
      rw [e]
      dsimp [unitLine,val]
      have nz : (2-t)^2 ≠ 0 := (pow_pos (sub_pos.mpr (valid t m).2) 2).ne'
      apply (eq_div_iff nz).mpr
      rw [add_mul,mul_assoc (2-r),div_mul_cancel₀ _ nz]
      ring
    rw [f]
    exact checkedSquare ord (side t m)
  simp_rw [eq]
  exact shiftProduct p a (a.trans ord) (pos l a ord) (pos u (a.trans ord) le_rfl)

theorem toFraction (h : Cell c T true l u) : Cell c T false l u := by
  obtain ⟨D,N,_,p,q,f,g,k⟩ := h
  exact ⟨D,N,by simp,p,q,f,g,k⟩

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
