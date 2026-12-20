import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Two changes of timing. All three choices share the same middle point. -/
namespace IntervalCertificates.Acoustic.Paired.TwoChanges

/-- Distance between the closed hulls of two nonempty intervals. -/
noncomputable def sep (a b c d : ℝ) : ℝ := max 0 (max (a-d) (c-b))

/-- The budget must cover the outside distance and both individual jumps. -/
noncomputable def threshold (a b c d e f : ℝ) : ℝ :=
  max (sep a b e f) (sep a b c d + sep c d e f)

theorem pieces (a b c d : ℝ) :
    0 ≤ sep a b c d ∧ a-d ≤ sep a b c d ∧ c-b ≤ sep a b c d :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem floorBound {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    sep a b c d ≤ |x-y| := by
  unfold sep
  exact max_le (abs_nonneg _) (max_le
    (le_trans (by linarith [hx.1,hy.2] : a-d ≤ x-y) (le_abs_self _))
    (le_trans (by linarith [hx.2,hy.1] : c-b ≤ -(x-y)) (neg_le_abs _)))

/-- Closed-interval witness for a given middle point. -/
theorem nearPoint {a b y : ℝ} (ab : a ≤ b) :
    ∃ x, (a ≤ x ∧ x ≤ b) ∧ |x-y| ≤ sep a b y y := by
  obtain ⟨h,i,j⟩ := pieces a b y y
  refine ⟨max a (y-sep a b y y), ⟨le_max_left _ _,max_le ab (by linarith)⟩, ?_⟩
  have lower : y-sep a b y y ≤ max a (y-sep a b y y) := le_max_right _ _
  have upper : max a (y-sep a b y y) ≤ y+sep a b y y :=
    max_le (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The middle point lies in an explicitly clipped interval. -/
theorem middle (a b c d e f B : ℝ) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    (bound : threshold a b c d e f ≤ B) :
    ∃ y, (c ≤ y ∧ y ≤ d) ∧ sep a b y y + sep e f y y ≤ B := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp bound
  obtain ⟨o,p,q⟩ := pieces a b e f
  obtain ⟨r,s,t⟩ := pieces a b c d
  obtain ⟨u,v,w⟩ := pieces c d e f
  let y := max (max c (a-B)) (max (e-B) ((a+e-B)/2))
  have upp : y ≤ d ∧ y ≤ b+B ∧ y ≤ f+B ∧ y ≤ (B+b+f)/2 := by
    unfold y
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals linarith
  have low : c ≤ y ∧ a-B ≤ y ∧ e-B ≤ y ∧ (a+e-B)/2 ≤ y := by
    have left : max c (a-B) ≤ y := le_max_left _ _
    have right : max (e-B) ((a+e-B)/2) ≤ y := le_max_right _ _
    obtain ⟨i,j⟩ := max_le_iff.mp left
    obtain ⟨k,l⟩ := max_le_iff.mp right
    exact ⟨i,j,k,l⟩
  obtain ⟨i,j,k,l⟩ := low
  obtain ⟨i',j',k',l'⟩ := upp
  refine ⟨y,⟨i,i'⟩,?_⟩
  unfold sep
  rw [← le_sub_iff_add_le]
  simp only [max_le_iff]
  repeat' apply And.intro
  all_goals rw [le_sub_comm]
  all_goals simp only [max_le_iff]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem closed (a b c d e f B : ℝ) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    (∃ x y z, (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) ∧ (e ≤ z ∧ z ≤ f) ∧
      |x-y| + |y-z| ≤ B) ↔ threshold a b c d e f ≤ B := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,cost⟩
    have triangle : |x-z| ≤ |x-y| + |y-z| := abs_sub_le _ _ _
    exact max_le ((floorBound hx hz).trans (triangle.trans cost))
      ((add_le_add (floorBound hx hy) (floorBound hy hz)).trans cost)
  intro h
  obtain ⟨y,hy,cost⟩ := middle a b c d e f B ab cd ef h
  obtain ⟨x,hx,h⟩ := nearPoint (y := y) ab
  obtain ⟨z,hz,h'⟩ := nearPoint (y := y) ef
  rw [abs_sub_comm] at h'
  exact ⟨x,y,z,hx,hy,hz,(add_le_add h h').trans cost⟩


/-- All right endpoints are excluded except for a common terminal point R.
    The cells need not form a partition in this result. -/
def inside (R a b x : ℝ) := a ≤ x ∧ x ≤ b ∧ (x < b ∨ x = R)

theorem strictPair {R a b c d x y : ℝ} (bx : b ≤ R) (dy : d ≤ R)
    (hx : inside R a b x) (hy : inside R c d y) (ne : x ≠ y) :
    sep a b c d < |x-y| := by
  obtain ⟨ax,xb,h⟩ := hx
  obtain ⟨cy,yd,k⟩ := hy
  unfold sep
  rcases lt_or_gt_of_ne ne with u | u
  · have v : x < b := h.resolve_right (by intro e; linarith)
    rw [abs_of_neg (sub_neg.mpr u), max_lt_iff, max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have v : y < d := k.resolve_right (by intro e; linarith)
    rw [abs_of_pos (sub_pos.mpr u), max_lt_iff, max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A closed-hull witness can be moved into its true cell at arbitrary
    positive precision, including a singleton at the right endpoint. -/
theorem inward {R a b x δ : ℝ} (valid : a < b ∨ b = R) (hx : a ≤ x ∧ x ≤ b)
    (eps : 0 < δ) : ∃ u, inside R a b u ∧ |u-x| ≤ δ := by
  obtain ⟨ax,xb⟩ := hx
  rcases valid with v | e
  · let u := max a (x-δ)
    have lo : x-δ ≤ u := le_max_right _ _
    have hi : u ≤ x := max_le ax (by linarith)
    have interior : u < b := max_lt v (by linarith)
    exact ⟨u,⟨le_max_left _ _,interior.le,Or.inl interior⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · have right : x < b ∨ x = R := (lt_or_eq_of_le xb).imp_right (fun h => h.trans e)
    exact ⟨x,⟨ax,xb,right⟩,by simpa using eps.le⟩

theorem perturb {x y u v δ : ℝ} (hu : |u-x| ≤ δ) (hv : |v-y| ≤ δ) :
    |u-v| ≤ |x-y| + 2*δ := by
  have t := abs_sub_le u x v
  have s := abs_sub_le x y v
  rw [abs_sub_comm v y] at hv
  linarith

/-- Exact real threshold. The budget can equal the infimum only if
    there is a common point in all three cells. -/
theorem exactBudget (R a b c d e f B : ℝ) (br : b ≤ R) (dr : d ≤ R) (fr : f ≤ R)
    (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    (ha : a < b ∨ b = R) (hc : c < d ∨ d = R) (he : e < f ∨ f = R) :
    (∃ x y z, inside R a b x ∧ inside R c d y ∧ inside R e f z ∧
      |x-y| + |y-z| ≤ B) ↔
    (0 ≤ B ∧ ∃ x, inside R a b x ∧ inside R c d x ∧ inside R e f x) ∨
      threshold a b c d e f < B := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,cost⟩
    have zero : 0 ≤ B := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans cost
    have xy := floorBound (a:=a) (b:=b) (c:=c) (d:=d) (x:=x) (y:=y)
      ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩
    have yz := floorBound (a:=c) (b:=d) (c:=e) (d:=f) (x:=y) (y:=z)
      ⟨hy.1,hy.2.1⟩ ⟨hz.1,hz.2.1⟩
    by_cases eq : x = y ∧ y = z
    · obtain ⟨rfl,rfl⟩ := eq
      exact Or.inl ⟨zero,x,hx,hy,hz⟩
    right
    have pair : sep a b c d + sep c d e f < B := by
      by_cases same : x = y
      · have diff : y ≠ z := fun bad => eq ⟨same,bad⟩
        exact lt_of_lt_of_le (add_lt_add_of_le_of_lt xy (strictPair dr fr hy hz diff)) cost
      exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (strictPair br dr hx hy same) yz) cost
    refine max_lt ?_ pair
    by_cases xz : x = z
    · have out := floorBound (a:=a) (b:=b) (c:=e) (d:=f) (x:=x) (y:=z)
        ⟨hx.1,hx.2.1⟩ ⟨hz.1,hz.2.1⟩
      rw [xz,sub_self,abs_zero] at out
      exact lt_of_le_of_lt out (lt_of_le_of_lt
        (add_nonneg (pieces a b c d).1 (pieces c d e f).1) pair)
    exact lt_of_lt_of_le (strictPair br fr hx hz xz) ((abs_sub_le x y z).trans cost)
  rintro (⟨nonneg,x,hx,hy,hz⟩ | gap)
  · exact ⟨x,x,x,hx,hy,hz,by simpa using nonneg⟩
  let T := threshold a b c d e f
  obtain ⟨x,y,z,hx,hy,hz,cost⟩ := (closed a b c d e f T ab cd ef).mpr le_rfl
  have eps : 0 < (B-T)/4 := by change T < B at gap; linarith
  obtain ⟨u,hu,u'⟩ := inward ha hx eps
  obtain ⟨v,hv,v'⟩ := inward hc hy eps
  obtain ⟨w,hw,w'⟩ := inward he hz eps
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  linarith only [perturb u' v',perturb v' w',cost]


/-- A share decreases when its numerator decreases and its complementary
    mass increases. Only signs and the two positive denominators matter. -/
theorem share (a b c d : ℝ) (a0 : 0 ≤ a) (b0 : 0 < a+b)
    (d0 : 0 ≤ d) (c0 : 0 < c+d) (ac : a ≤ c) (db : d ≤ b) :
    a / (a+b) ≤ c / (c+d) := by
  rw [div_le_div_iff₀ b0 c0]
  have ad := mul_le_mul_of_nonneg_right ac d0
  have dc := mul_le_mul_of_nonneg_left db (a0.trans ac)
  linarith only [ad,dc]

/-- Dominance of the four additive coordinates, after installing the same
    continuation. The two coordinate pairs are score sum and count minus sum. -/
theorem dominance (a b c d e f g h : ℝ)
    (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (d0 : 0 < d)
    (e0 : 0 < e) (f0 : 0 < f) (g0 : 0 < g) (h0 : 0 < h)
    (ae : a ≤ e) (fb : f ≤ b) (gc : g ≤ c) (dh : d ≤ h) :
    a / (a+b) - c / (c+d) ≤ e / (e+f) - g / (g+h) :=
  sub_le_sub (share a b e f a0.le (add_pos a0 b0) f0.le (add_pos e0 f0) ae fb)
    (share g h c d g0.le (add_pos g0 h0) d0.le (add_pos c0 d0) gc dh)

end IntervalCertificates.Acoustic.Paired.TwoChanges
