import IntervalCertificates.PairedRatioBernstein

/- Exact characterization by finite affine Bernstein certificates. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio
noncomputable section

variable {ι : Type*} {n m v w : ι → ℝ} {l u τ : ℝ}

def data (n m v w : ι → ℝ) (τ : ℝ) (i : ι) := scaled (n i) (m i) (v i) (w i) τ

def Certified (n m v w : ι → ℝ) (τ l u : ℝ) : Prop :=
  Split (Certificate (fun i => n i / m i) (data n m v w τ)) l u

/-- An arbitrary row may use any cell containing its ratio. -/
theorem localCentre (hm : ∀ i, 0 < m i) (h : Certified n m v w τ l u)
    (r : ℝ) (hr : l ≤ r) (hu : r ≤ u) :
    ∃ z, ∀ i, 0 ≤ gap (n i) (v i) (w i) τ r + z*slope (n i) (m i) r := by
  obtain ⟨x,y,a,b,p,safe⟩ := atSplit h hr hu
  refine ⟨val p r,fun i => (scaleEq (hm i)).mpr ?_⟩
  have e := bernsteinSound (safe i) a b
  rw [costPoly] at e
  exact e

theorem insideMix {N M X Y t : ℝ} (hm : 0 < M) (hy : 0 < Y)
    (ht : 0 ≤ t) (h1 : t ≤ 1)
    (a : l ≤ N/M ∧ N/M ≤ u) (b : l ≤ X/Y ∧ X/Y ≤ u) :
    l ≤ mix N X t / mix M Y t ∧ mix N X t / mix M Y t ≤ u := by
  rw [le_div_iff₀ (mixPos hm hy ht h1),div_le_iff₀ (mixPos hm hy ht h1)]
  unfold mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mp a.1) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mp b.1) ht]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp a.2) (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mp b.2) ht]

theorem certifiedToSegments (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (bounds : ∀ i, l ≤ n i/m i ∧ n i/m i ≤ u)
    (h : Certified n m v w τ l u) : Segments n m v w τ := by
  intro i j t ht hu
  obtain ⟨a,b⟩ := insideMix (hm i) (hm j) ht hu (bounds i) (bounds j)
  obtain ⟨z,safe⟩ := localCentre hm h _ a b
  apply own (z := z) (mixPos (hn i) (hn j) ht hu) (mixPos (hm i) (hm j) ht hu)
  have p := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (safe i)) (mul_nonneg ht (safe j))
  unfold gap slope mix at p ⊢
  linarith only [p]

variable [Fintype ι]

theorem centresToCertified (hm : ∀ i, 0 < m i) (hr : l ≤ u)
    (lo : ∃ i, n i/m i ≤ l) (hi : ∃ i, u ≤ n i/m i)
    (a : Centres n m v w τ) : Certified n m v w τ l u := by
  let s i := n i/m i
  let g := data n m v w τ
  have b (r : ℝ) : ∃ z, ∀ i, 0 ≤ val (g i) r + z*(r-s i) := by
    obtain ⟨z,h⟩ := a r
    exact ⟨z,fun i => (scaleEq (hm i)).mp (h i)⟩
  refine refineSplit (cutAll hr s) (fun x y hx h hy side => ?_)
  rcases h.eq_or_lt with e|e
  · subst y
    obtain ⟨z,f⟩ := b x
    let p : Line := ⟨z,0⟩
    refine .leaf h ⟨p,fun i => ?_⟩
    have pos : 0 ≤ quad p.d (linear (s i) (g i) p) (constant (s i) (g i) p) x := by
      rw [costPoly]
      simpa only [val,p,zero_mul,add_zero] using f i
    exact stationaryCut le_rfl pos pos (le_total _ _)
  obtain ⟨i,ii⟩ := lo
  obtain ⟨j,jj⟩ := hi
  refine refineSplit (singleCell s g e ⟨i,ii.trans hx⟩ ⟨j,hy.trans jj⟩ side)
    (fun _ _ _ xy _ cert => ?_)
  obtain ⟨t,good⟩ := oneCut cert (fun r _ _ => b r)
  exact refineSplit (cutOne xy t) fun a b c d e f => .leaf d (good a b c d e f)

/-- Finite certificates are necessary and sufficient on the exact closed
    interval of ratios. No distinctness of the endpoints is required. -/
theorem certificateIff (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (bounds : ∀ i, l ≤ n i/m i ∧ n i/m i ≤ u)
    (lo : ∃ i, n i/m i = l) (hi : ∃ i, n i/m i = u) :
    Certified n m v w τ l u ↔ Segments n m v w τ := by
  refine ⟨certifiedToSegments hn hm bounds,fun a => ?_⟩
  obtain ⟨i,ii⟩ := lo
  obtain ⟨j,jj⟩ := hi
  exact centresToCertified hm (ii.ge.trans (bounds i).2) ⟨i,ii.le⟩ ⟨j,jj.ge⟩ (segmentsToCentres hn hm a)

theorem hullByCertificates (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (bounds : ∀ i, l ≤ n i/m i ∧ n i/m i ≤ u)
    (lo : ∃ i, n i/m i = l) (hi : ∃ i, n i/m i = u) :
    Hull n m v w τ ↔ Certified n m v w τ l u :=
  (hullCriterion hn hm).symm.trans (certificateIff hn hm bounds lo hi).symm

end
end IntervalCertificates.Acoustic.Paired.Ratio
