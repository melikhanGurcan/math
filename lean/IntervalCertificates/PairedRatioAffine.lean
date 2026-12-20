import IntervalCertificates.PairedRatioCuts

/- After division by the second count, any two distinct slopes differ by
   a constant. Their equalizer is affine in the ratio. This gives a finite
   construction without solving quadratic equations. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
open Finset
noncomputable section

variable {ι : Type*} {l u : ℝ}

theorem belowTrans {p q s : Line} (a : Below p q l u) (b : Below q s l u) :
    Below p s l u := fun x hx hy => (a x hx hy).trans (b x hx hy)

/-- Take row minima, then the largest such minimum, with comparisons valid
    on the whole cell. The two conclusions are the required inequalities. -/
theorem maxMinLine (I J : Finset ι) (hi : I.Nonempty) (hj : J.Nonempty)
    (f : ι × ι → Line) (cmp : ∀ i j, Below (f i) (f j) l u ∨ Below (f j) (f i) l u) :
    ∃ k ∈ I, ∃ t ∈ J, (∀ i ∈ I, ∃ j ∈ J, Below (f (i,j)) (f (k,t)) l u) ∧
      (∀ j ∈ J, Below (f (k,t)) (f (k,j)) l u) := by
  have h (i : ι) : ∃ j ∈ J, ∀ k ∈ J, Below (f (i,j)) (f (i,k)) l u :=
    leastOn J hj _ (fun j k => cmp (i,j) (i,k)) (fun _ _ _ => belowTrans)
  let b (i : ι) := Classical.choose (h i)
  have row (i : ι) : b i ∈ J ∧ ∀ k ∈ J, Below (f (i,b i)) (f (i,k)) l u :=
    Classical.choose_spec (h i)
  obtain ⟨k,mem,best⟩ := leastOn I hi (fun i j => Below (f (j,b j)) (f (i,b i)) l u)
    (fun i j => cmp (j,b j) (i,b i)) (fun _ _ _ g d => belowTrans d g)
  exact ⟨k,mem,b k,(row k).1,fun i m => ⟨b i,(row i).1,best i m⟩,(row k).2⟩

def scaled (n m v w τ : ℝ) : Line := ⟨(v - τ*n)/m, -w/m⟩

def separator (x y : ℝ) (g h : Line) : Line :=
  ⟨(h.c - g.c)/(y-x),(h.d - g.d)/(y-x)⟩

theorem scaleEq {n m v w τ r z : ℝ} (hm : 0 < m) :
    0 ≤ gap n v w τ r + z*slope n m r ↔
      0 ≤ val (scaled n m v w τ) r + z*(r-n/m) := by
  have f (x : ℝ) : m*(x/m) = x := mul_div_cancel₀ _ hm.ne'
  have eq : gap n v w τ r + z*slope n m r =
      m*(val (scaled n m v w τ) r + z*(r-n/m)) := by
    unfold gap slope scaled val
    dsimp
    rw [mul_add,mul_add,f,← mul_assoc,f,mul_left_comm m z,mul_sub m r,f]
    ring
  rw [eq]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h hm,fun h => mul_nonneg hm.le h⟩

theorem equalizer (g h : Line) {x y : ℝ} (xy : x < y) (r : ℝ) :
    val g r + val (separator x y g h) r*(r-x) =
    val h r + val (separator x y g h) r*(r-y) := by
  have e : val (separator x y g h) r*(y-x) = val h r - val g r := by
    have f (z : ℝ) : z/(y-x)*(y-x) = z := div_mul_cancel₀ _ (sub_pos.mpr xy).ne'
    dsimp [val,separator]
    rw [add_mul,f,mul_right_comm _ r,f]
    ring
  linarith

theorem separatorWorks {g h : Line} {x y r z : ℝ} (xy : x < y) (a : x ≤ r) (b : r ≤ y)
    (first : 0 ≤ val g r + z*(r-x)) (second : 0 ≤ val h r + z*(r-y)) :
    0 ≤ val g r + val (separator x y g h) r*(r-x) ∧
    0 ≤ val h r + val (separator x y g h) r*(r-y) := by
  have e := equalizer g h xy r
  rw [← e, and_self]
  rcases le_total z (val (separator x y g h) r) with k|k
  · exact first.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right k (sub_nonneg.mpr a)))
  rw [e]
  exact second.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right k (sub_nonpos.mpr b)))

variable [Fintype ι]

def Saddle (s : ι → ℝ) (g : ι → Line) (x y : ℝ) : Prop :=
  ∃ i j, s i ≤ x ∧ y ≤ s j ∧ s i < s j ∧
    ∀ r, x ≤ r → r ≤ y → ∀ k,
      val (g i) r + val (separator (s i) (s j) (g i) (g j)) r*(r-s i) ≤
      val (g k) r + val (separator (s i) (s j) (g i) (g j)) r*(r-s k)

omit [Fintype ι] in
theorem compareCosts {x y z : ℝ} {g h : Line} (xy : x < y) (r : ℝ) :
    val g r + z*(r-x) ≤ val h r + z*(r-y) ↔ z ≤ val (separator x y g h) r := by
  have e := equalizer g h xy r
  have q : z * (y-x) ≤ val (separator x y g h) r * (y-x) ↔ z ≤ val (separator x y g h) r :=
    mul_le_mul_iff_left₀ (sub_pos.mpr xy)
  rw [← q]
  constructor <;> intro b <;> linarith

/-- The split at count ratios has already been performed. Every row is on
    one of the two sides, so a max-min of affine equalizers suffices. -/
theorem singleCell (s : ι → ℝ) (g : ι → Line)
    (hu : l < u) (lo : ∃ i, s i ≤ l) (hi : ∃ i, u ≤ s i)
    (side : ∀ i, s i ≤ l ∨ u ≤ s i) : Split (Saddle s g) l u := by
  let I := univ.filter (fun i => s i ≤ l)
  let J := univ.filter (fun i => u ≤ s i)
  obtain ⟨i,ii⟩ := lo
  obtain ⟨j,jj⟩ := hi
  have iMem : I.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,ii⟩⟩
  have jMem : J.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,jj⟩⟩
  let f (t : ι × ι) := separator (s t.1) (s t.2) (g t.1) (g t.2)
  refine refineSplit (orderLines hu.le f) (fun x y hx h hy cmp => ?_)
  obtain ⟨a,ma,b,mb,lower,upper⟩ := maxMinLine I J iMem jMem f cmp
  have ha : s a ≤ l := (mem_filter.mp ma).2
  have hb : u ≤ s b := (mem_filter.mp mb).2
  refine .leaf h ⟨a,b,ha.trans hx,hy.trans hb,(ha.trans_lt hu).trans_le hb,fun r xh yh k => ?_⟩
  have right (t : ι) (mt : t ∈ J) :
      val (g a) r + val (f (a,b)) r*(r-s a) ≤ val (g t) r + val (f (a,b)) r*(r-s t) :=
    (compareCosts ((ha.trans_lt hu).trans_le (mem_filter.mp mt).2) r).mpr (upper t mt r xh yh)
  rcases side k with hk|hk
  · obtain ⟨t,mt,le⟩ := lower k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    have ht : u ≤ s t := (mem_filter.mp mt).2
    refine (right t mt).trans ?_
    have e := equalizer (g k) (g t) ((hk.trans_lt hu).trans_le ht) r
    have p := mul_le_mul_of_nonneg_right (le r xh yh) (sub_nonneg.mpr (hk.trans (hx.trans xh)))
    have q := mul_le_mul_of_nonpos_right (le r xh yh) (sub_nonpos.mpr ((yh.trans hy).trans ht))
    dsimp [f] at p q ⊢
    linarith
  exact right k (mem_filter.mpr ⟨mem_univ _,hk⟩)

def AffineCell (n m v w : ι → ℝ) (τ l u : ℝ) : Prop :=
  ∃ p, ∀ r, l ≤ r → r ≤ u →
    ∀ i, 0 ≤ gap (n i) (v i) (w i) τ r + val p r*slope (n i) (m i) r

variable {n m v w : ι → ℝ} {τ : ℝ}

theorem affineSplit (hm : ∀ i, 0 < m i) (hr : l ≤ u)
    (lo : ∃ i, n i/m i ≤ l) (hi : ∃ i, u ≤ n i/m i)
    (a : Centres n m v w τ) : Split (AffineCell n m v w τ) l u := by
  let s i := n i/m i
  let g i := scaled (n i) (m i) (v i) (w i) τ
  have b (r : ℝ) : ∃ z, ∀ i, 0 ≤ val (g i) r + z*(r-s i) := by
    obtain ⟨z,h⟩ := a r
    exact ⟨z,fun i => (scaleEq (hm i)).mp (h i)⟩
  refine refineSplit (cutAll hr s) (fun x y hx h hy side => ?_)
  rcases h.eq_or_lt with e|e
  · obtain ⟨z,f⟩ := a x
    refine .leaf h ⟨⟨z,0⟩,fun r r1 r2 i => ?_⟩
    have er : r = x := le_antisymm (r2.trans e.ge) r1
    simpa only [er,val,zero_mul,add_zero] using f i
  obtain ⟨i,ii⟩ := lo
  obtain ⟨j,jj⟩ := hi
  refine refineSplit (singleCell s g e ⟨i,ii.trans hx⟩ ⟨j,hy.trans jj⟩ side)
    (fun _ _ _ xy _ cert => ?_)
  obtain ⟨k,t,hk,ht,ord,good⟩ := cert
  refine .leaf xy ⟨separator (s k) (s t) (g k) (g t),fun r c d j => ?_⟩
  obtain ⟨z,f⟩ := b r
  have p := separatorWorks ord (hk.trans c) (d.trans ht) (f k) (f t)
  exact (scaleEq (hm j)).mpr (p.1.trans (good r c d j))

end
end IntervalCertificates.Acoustic.Paired.Ratio
