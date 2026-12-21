import IntervalCertificates.PairedMeanWitness

/- At positive effective target, one affine rule works after a single
   split. Two rows can force this split even with fractional rules. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {g k x E a l u : ℝ} {aff : Bool}

def rule (g k a : ℝ) : Line := ⟨g-k*a-k*a*(1-a),k*(1-a)^2⟩

theorem squareForm (g k x E a r : ℝ) :
    clearCost g k x E unitLine (rule g k a) r =
    (1+r)*err k x E a + k*(1-x)*(dev a r)^2 := by
  rw [unitCost]
  unfold cost dev err rule val
  dsimp
  ring

theorem devSquare (hc : 0 ≤ k) (side : 0 ≤ dev a l * dev a u) :
    Checked (fun r => k*(dev a r)^2) l u := by
  let A := k*(1-a)^2
  let B := -2*a*(1-a)*k
  let C := k*a^2
  have eq (r) : quad A B C r = k*(dev a r)^2 := by
    unfold quad A B C dev
    ring
  refine ⟨A,B,C,⟨by rw [eq]; exact mul_nonneg hc (sq_nonneg _),?_,
    by rw [eq]; exact mul_nonneg hc (sq_nonneg _)⟩,eq⟩
  have mid : middle A B C l u = k*(dev a l*dev a u) := by
    unfold middle A B C dev
    ring
  rw [mid]
  exact mul_nonneg hc side

theorem positivePiece (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hk : 0 < k) (ha : a < 1) (ok : ∀ i, 0 ≤ err k (p i) (e i) a)
    (hl : 0 ≤ l) (ord : l ≤ u) (side : u ≤ ratio a ∨ ratio a ≤ l) :
    Cell p e g k aff l u := by
  refine ⟨unitLine,rule g k a,fun _ => rfl,by simp [unitLine,val],
    by simp [unitLine,val],fun i => ?_⟩
  have lin : Checked (fun r => (1+r)*err k (p i) (e i) a) l u := by
    apply affineCheck (err k (p i) (e i) a) (err k (p i) (e i) a)
    · intro r; ring
    · exact mul_nonneg (by linarith) (ok i)
    exact mul_nonneg (by linarith) (ok i)
  have side' : 0 ≤ dev a l * dev a u := by
    rw [devEq ha,devEq ha]
    have h := (sub_pos.mpr ha).le
    rcases side with b|b
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (ord.trans b)))
        (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr b))
    exact mul_nonneg (mul_nonneg h (sub_nonneg.mpr b))
        (mul_nonneg h (sub_nonneg.mpr (b.trans ord)))
  rw [show clearCost g k (p i) (e i) unitLine (rule g k a) =
    (fun r => (1+r)*err k (p i) (e i) a + k*(1-p i)*(dev a r)^2) from
      funext (squareForm g k (p i) (e i) a)]
  exact checkedAdd lin (devSquare (mul_nonneg hk.le (sub_nonneg.mpr (hp i).2.le)) side')

theorem positiveUpper [Fintype ι] [Nonempty ι] (hp : ∀ i, 0 < p i ∧ p i < 1)
    (h : Valid p e g k) (hk : 0 < k) (hl : 0 ≤ l) (ord : l ≤ u) (aff : Bool) :
    ∃ n ≤ 2, Pieces (Cell p e g k aff) l u n := by
  obtain ⟨a,_,ha,ok,_⟩ := common hp h hk
  rcases le_total u (ratio a) with b|b
  · exact ⟨1,by decide,.leaf ord (positivePiece hp hk ha ok hl ord (.inl b))⟩
  rcases le_total (ratio a) l with c|c
  · exact ⟨1,by decide,.leaf ord (positivePiece hp hk ha ok hl ord (.inr c))⟩
  exact ⟨1+1,by decide,.join (.leaf c (positivePiece hp hk ha ok hl c (.inl le_rfl)))
    (.leaf b (positivePiece hp hk ha ok (hl.trans c) b (.inr le_rfl)))⟩

theorem zeroUpper (he : ∀ i, 0 ≤ e i) (p : ι → ℝ) (g : ℝ)
    (hl : 0 ≤ l) (ord : l ≤ u) (aff : Bool) : Pieces (Cell p e g 0 aff) l u 1 := by
  refine .leaf ord ⟨unitLine,⟨g,0⟩,fun _ => rfl,by simp [unitLine,val],
    by simp [unitLine,val],fun i => ?_⟩
  have h (r) : clearCost g 0 (p i) (e i) unitLine ⟨g,0⟩ r = (1+r)*e i := by
    simp [unitCost,cost,val]
  apply affineCheck (e i) (e i)
  · intro r; rw [h]; ring
  all_goals rw [h]; exact mul_nonneg (by linarith) (he i)

theorem atLeastOne {P : ℝ → ℝ → Prop} {n : ℕ} (h : Pieces P l u n) : 1 ≤ n := by
  induction h with
  | leaf => exact le_rfl
  | join _ _ h₁ h₂ => omega

theorem oneLeaf {P : ℝ → ℝ → Prop} {n : ℕ} (h : Pieces P l u n) (h1 : n ≤ 1) :
    P l u := by
  cases h with
  | leaf _ a => exact a
  | join a b =>
    have := atLeastOne a
    have := atLeastOne b
    omega

def twoShares (i : Bool) : ℝ := if i then 3/8 else 5/8

theorem positiveSharp (aff : Bool) :
    let P := Cell twoShares (fun _ => 1/64) 0 1 aff
    Pieces P (3/5) (5/3) 2 ∧ ∀ n, Pieces P (3/5) (5/3) n → 2 ≤ n := by
  have hp (i) : 0 < twoShares i ∧ twoShares i < 1 := by cases i <;> norm_num [twoShares]
  have ok (i) : 0 ≤ err 1 (twoShares i) (1/64) (1/2) := by
    cases i <;> norm_num [err,twoShares]
  have h {l u : ℝ} := positivePiece (l := l) (u := u) (e := fun _ => 1/64) hp (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ)/2 < 1) ok (g := 0) (aff := aff)
  constructor
  · exact .join (x := 1) (i := 1) (j := 1)
      (.leaf (by norm_num) (h (by norm_num) (by norm_num) (.inl (by norm_num [ratio]))))
      (.leaf (by norm_num) (h (by norm_num) (by norm_num) (.inr (by norm_num [ratio]))))
  intro n cert
  by_contra! bad
  obtain ⟨D,N,_,pos,_,checks⟩ := oneLeaf cert (by omega)
  have lo : (3:ℝ)/5 < 1 := by norm_num
  have hi : (1:ℝ) < 5/3 := by norm_num
  have i := checks true
  have j := checks false
  have z : clearCost 0 1 (twoShares true) (1/64) D N 1 = 0 := by
    have h₁ := checkedValue i lo.le hi.le
    have h₂ := checkedValue j lo.le hi.le
    norm_num [clearCost,twoShares,dev] at h₁ h₂ ⊢
    linarith
  have hz := checkedInteriorZero i lo hi z (3/5)
  norm_num [clearCost,twoShares,dev] at hz
  linarith

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean
