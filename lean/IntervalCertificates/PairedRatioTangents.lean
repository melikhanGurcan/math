import IntervalCertificates.PairedRatioSize

/- Local certificates for attaining the contact lower bounds. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

def FullCell (T : Finset ℝ) (aff : Bool) (l u : ℝ) : Prop :=
  ∃ D N : Line, (aff = true → D.d = 0) ∧ 0 < val D l ∧ 0 < val D u ∧
    Checked (upperCost D N) l u ∧ (∀ t ∈ T, Checked (lowerCost D N t) l u) ∧
    Checked (fun r => val N r * (r-1)) l u

variable {l u t : ℝ} {f g : ℝ → ℝ} {T : Finset ℝ} {aff : Bool} {n : ℕ}

theorem dropZero (h : Pieces (FullCell T aff) l u n) : Pieces (ContactCell T aff) l u n := by
  induction h with
  | leaf a b =>
    obtain ⟨D,N,c,d,e,p,q,_⟩ := b
    exact .leaf a ⟨D,N,c,d,e,p,q⟩
  | join _ _ a b => exact .join a b

theorem checkedAdd (a : Checked f l u) (b : Checked g l u) : Checked (fun x => f x + g x) l u := by
  obtain ⟨A,B,C,⟨x,y,z⟩,h⟩ := a
  obtain ⟨D,E,F,⟨p,q,r⟩,k⟩ := b
  refine ⟨A+D,B+E,C+F,⟨?_,?_,?_⟩,fun t => ?_⟩
  · unfold quad at *; linarith
  · unfold middle at *; linarith
  · unfold quad at *; linarith
  dsimp only
  rw [← h,← k]
  unfold quad; ring

theorem checkedProduct (p q : Line) (pl : 0 ≤ val p l) (pu : 0 ≤ val p u)
    (ql : 0 ≤ val q l) (qu : 0 ≤ val q u) :
    Checked (fun r => val p r * val q r) l u := by
  let A := p.d*q.d
  let B := p.c*q.d + p.d*q.c
  let C := p.c*q.c
  have e (r : ℝ) : quad A B C r = val p r * val q r := by unfold A B C quad val; ring
  refine ⟨A,B,C,⟨by rw [e]; exact mul_nonneg pl ql,?_,by rw [e]; exact mul_nonneg pu qu⟩,e⟩
  have h : middle A B C l u = (val p l*val q u + val p u*val q l)/2 := by
    unfold A B C middle val; ring
  rw [h]
  exact div_nonneg (add_nonneg (mul_nonneg pl qu) (mul_nonneg pu ql)) (by norm_num)

def squareCost (t r : ℝ) := (r-t)^2 / (2-t)^2

theorem checkedSquare (ord : l ≤ u) (side : t ≤ l ∨ u ≤ t) : Checked (squareCost t) l u := by
  let b := 1/(2-t)^2
  have p : 0 ≤ b := div_nonneg zero_le_one (sq_nonneg _)
  have e (r : ℝ) : quad b (-2*t*b) (t^2*b) r = squareCost t r := by
    unfold quad squareCost b; ring
  have q (r : ℝ) : 0 ≤ quad b (-2*t*b) (t^2*b) r := by
    rw [e]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨_,_,_,⟨q l,?_,q u⟩,e⟩
  rw [show middle b (-2*t*b) (t^2*b) l u = (l-t)*(u-t)*b by unfold middle; ring]
  apply mul_nonneg _ p
  rcases side with a|a
  · exact mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (a.trans ord))
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr a)

def unitLine : Line := ⟨1,0⟩
def tangent (t : ℝ) : Line := ⟨(2-2*t)/(2-t)^2,1/(2-t)^2⟩
def shift : Line := ⟨-1,1⟩

theorem atTangent (t r : ℝ) : val (tangent t) r = (r+2-2*t)/(2-t)^2 := by
  dsimp [val,tangent]; ring

theorem positiveTangent (a : t < 3/2) (h : 1 ≤ l) : 0 < val (tangent t) l := by
  rw [atTangent]
  exact div_pos (by linarith) (pow_pos (by linarith) 2)

theorem topSquare (ht : t < 2) (r : ℝ) : upperCost unitLine (tangent t) r = squareCost t r := by
  unfold upperCost squareCost
  rw [atTangent]
  have e := div_mul_cancel₀ (r+2-2*t) (pow_pos (sub_pos.mpr ht) 2).ne'
  apply (eq_div_iff (pow_pos (sub_pos.mpr ht) 2).ne').mpr
  rw [add_mul,mul_right_comm _ (r-2),e]
  dsimp [unitLine,val]; ring

theorem bottomSquare (p : Line) (t r : ℝ) :
    lowerCost unitLine p t r = squareCost t r + (val p r - val (tangent t) r)*(r-1) := by
  unfold lowerCost squareCost
  rw [atTangent]
  dsimp [unitLine,val]; ring

theorem shiftProduct (p : Line) (a : 1 ≤ l) (b : 1 ≤ u) (x : 0 ≤ val p l) (y : 0 ≤ val p u) :
    Checked (fun r => val p r * (r-1)) l u := by
  have e (r : ℝ) : val shift r = r-1 := by dsimp [val,shift]; ring
  simpa only [e] using checkedProduct p shift x y (by rw [e]; linarith) (by rw [e]; linarith)

def GoodKnots (T : Finset ℝ) := ∀ t ∈ T, 1 < t ∧ t < 3/2
def Dominates (T : Finset ℝ) (t r : ℝ) := ∀ i ∈ T, val (tangent i) r ≤ val (tangent t) r

theorem tangentPiece (valid : GoodKnots T) (mem : t ∈ T)
    (a : 1 ≤ l) (ord : l ≤ u) (side : ∀ i ∈ T, i ≤ l ∨ u ≤ i)
    (left : Dominates T t l) (right : Dominates T t u) : FullCell T true l u := by
  have h := (valid t mem).2
  have b := a.trans ord
  refine ⟨unitLine,tangent t,fun _ => rfl, by simp [unitLine,val],by simp [unitLine,val],
    ?_,?_,shiftProduct _ a b (positiveTangent h a).le (positiveTangent h b).le⟩
  · rw [show upperCost unitLine (tangent t) = squareCost t from funext (topSquare (by linarith))]
    exact checkedSquare ord (side t mem)
  intro i mi
  let p : Line := ⟨(tangent t).c-(tangent i).c,(tangent t).d-(tangent i).d⟩
  have e (r : ℝ) : val p r = val (tangent t) r - val (tangent i) r := by dsimp [p,val]; ring
  have q := shiftProduct p a b (by rw [e]; exact sub_nonneg.mpr (left i mi))
    (by rw [e]; exact sub_nonneg.mpr (right i mi))
  rw [show lowerCost unitLine (tangent t) i =
    (fun r => squareCost i r + val p r * (r-1)) from funext fun r => by rw [bottomSquare,e]]
  exact checkedAdd (checkedSquare ord (side i mi)) q

end
end IntervalCertificates.Acoustic.Paired.Ratio
