import IntervalCertificates.PairedRatioTangents

/- Normalization of rows whose total mean is affine in the first share. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

def ratio (x : ℝ) := x/(1-x)

def dev (x r : ℝ) := r - x*(1+r)

def cost (g k x e z r : ℝ) := (1+r)*e + dev x r*(z-g+k*x)

def clearCost (g k x e : ℝ) (D N : Line) (r : ℝ) :=
  (1+r)*e*val D r + dev x r*(val N r + (k*x-g)*val D r)

variable {ι : Type*} {p e : ι → ℝ} {g k x y a r l u : ℝ}

def Valid (p e : ι → ℝ) (g k : ℝ) :=
  ∀ r : ℝ, 0 < r → ∃ z : ℝ, ∀ i, 0 ≤ cost g k (p i) (e i) z r

def Cell (p e : ι → ℝ) (g k : ℝ) (aff : Bool) (l u : ℝ) :=
  ∃ D N : Line, (aff = true → D.d = 0) ∧ 0 < val D l ∧ 0 < val D u ∧
    ∀ i, Checked (clearCost g k (p i) (e i) D N) l u

theorem normalize (g b t x e z r n m v w S : ℝ)
    (hn : n = S*x) (hm : m = S*(1-x))
    (ht : v+w = S*(g+b*x))
    (he : v = S*(e+(g+t)*x-(t-b)*x^2)) :
    gap n v w t r + z*slope n m r = S*cost g (t-b) x e z r := by
  have hw : w = S*(g+b*x)-v := by linarith only [ht]
  rw [hn,hm,hw,he]
  unfold gap slope cost dev
  ring

theorem mixResidual (g b t x y E F s : ℝ) :
    mix (E+(g+t)*x-(t-b)*x^2) (F+(g+t)*y-(t-b)*y^2) s -
      (g+t)*mix x y s + (t-b)*(mix x y s)^2 =
    mix E F s - (t-b)*s*(1-s)*(x-y)^2 := by
  unfold mix
  ring

theorem ofCentres {n m v w S : ι → ℝ} {b t : ℝ}
    (h : Centres n m v w t) (pos : ∀ i, 0 < S i)
    (hn : ∀ i, n i = S i*p i) (hm : ∀ i, m i = S i*(1-p i))
    (ht : ∀ i, v i+w i = S i*(g+b*p i))
    (he : ∀ i, v i = S i*(e i+(g+t)*p i-(t-b)*(p i)^2)) :
    Valid p e g (t-b) := by
  intro r _
  obtain ⟨z,hz⟩ := h r
  refine ⟨z,fun i => ?_⟩
  have hi := hz i
  rw [normalize _ _ _ _ _ _ _ _ _ _ _ _ (hn i) (hm i) (ht i) (he i)] at hi
  exact nonneg_of_mul_nonneg_right hi (pos i)

theorem ratioOrder (hx : x < 1) (hy : y < 1) :
    ratio x ≤ ratio y ↔ x ≤ y := by
  rw [ratio,ratio,div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith

theorem devEq (hx : x < 1) (r : ℝ) : dev x r = (1-x)*(r-ratio x) := by
  unfold dev ratio
  rw [mul_sub,mul_div_cancel₀ x (sub_pos.mpr hx).ne']
  ring

theorem ownSlack (hp : ∀ i, 0 < p i ∧ p i < 1) (h : Valid p e g k) (i : ι) :
    0 ≤ e i := by
  have b := (hp i).2
  have a : 0 < ratio (p i) := div_pos (hp i).1 (sub_pos.mpr b)
  obtain ⟨z,hz⟩ := h _ a
  have hi := hz i
  rw [cost,devEq b,sub_self,mul_zero,zero_mul,add_zero] at hi
  exact nonneg_of_mul_nonneg_right hi (by linarith)

theorem unitCost (g k x e : ℝ) (N : Line) (r : ℝ) :
    clearCost g k x e unitLine N r = cost g k x e (val N r) r := by
  unfold clearCost cost unitLine val
  dsimp
  ring

theorem affineCheck {f : ℝ → ℝ} (c d : ℝ) (eq : ∀ r, f r = c+d*r)
    (hl : 0 ≤ f l) (hu : 0 ≤ f u) : Checked f l u := by
  rw [eq] at hl hu
  refine ⟨0,d,c,⟨?_,?_,?_⟩,fun t => ?_⟩
  · unfold quad; linarith
  · unfold middle; linarith
  · unfold quad; linarith
  rw [eq]
  unfold quad
  ring

theorem oneShare (h : ∀ i, p i = a) (he : ∀ i, 0 ≤ e i)
    (ha : 0 < a) (hb : a < 1) (aff : Bool) (g k : ℝ) :
    Pieces (Cell p e g k aff) (ratio a) (ratio a) 1 := by
  refine .leaf le_rfl ⟨unitLine,⟨g-k*a,0⟩,fun _ => rfl,by simp [val,unitLine],
    by simp [val,unitLine],fun i => ?_⟩
  have t : 0 < ratio a := div_pos ha (sub_pos.mpr hb)
  have pos := mul_nonneg (show 0 ≤ 1 + ratio a by linarith) (he i)
  apply affineCheck (e i) (e i)
  · intro r
    rw [unitCost,h]
    unfold cost val
    dsimp
    ring
  all_goals
    rw [unitCost,h,cost,devEq hb,sub_self,mul_zero,zero_mul,add_zero]
    exact pos

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
