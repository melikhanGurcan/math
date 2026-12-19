import IntervalCertificates.CellTests

/- Embed the local tests at any position. Before the tested slope all
   weights vanish. An optional second block reads the sign at zero.
   Every remaining block extends the current pair at slope two. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

private def testPair (k : ℕ) (x : ℝ) (second : Bool) : ℕ → ℝ × ℝ :=
  Nat.rec (motive := fun _ => ℝ × ℝ) (0,0) fun j p =>
    if j = k then ((1+x)/2, (1-x)/2)
    else if second = true ∧ j = k+1 then (x/2, 1-x/2)
    else (2*p.1 + 4*p.2, 0)

private theorem testPairStep (k : ℕ) (x : ℝ) (second : Bool) (j : ℕ) :
    testPair k x second (j+1) =
      if j = k then ((1+x)/2, (1-x)/2)
      else if second = true ∧ j = k+1 then (x/2, 1-x/2)
      else (2*(testPair k x second j).1 + 4*(testPair k x second j).2, 0) := rfl

private def testExtra (k : ℕ) (x : ℝ) (second : Bool) (j : ℕ) : ℝ :=
  if j = k then 1
  else if second = true ∧ j = k+1 then 0
  else
    let p := testPair k x second j
    p.1 + 3*p.2

private theorem testPrefix (k : ℕ) (x : ℝ) (second : Bool) {n : ℕ} (hn : n ≤ k) :
    testPair k x second n = (0, 0) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    have h : j ≠ k := by omega
    have h' : j ≠ k + 1 := by omega
    simp [testPairStep, h, h', ih (by omega)]

private theorem testPairNonneg (k : ℕ) (x : ℝ) (second : Bool)
    (hx : -1 ≤ x) (hx' : x ≤ 1) (hs : second = true → 0 ≤ x) (n : ℕ) :
    0 ≤ (testPair k x second n).1 ∧ 0 ≤ (testPair k x second n).2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    rw [testPairStep]
    split
    · constructor <;> dsimp <;> linarith
    · split
      · next h => exact ⟨div_nonneg (hs h.1) (by norm_num), by dsimp; linarith⟩
      · exact ⟨by dsimp; linarith only [ih.1, ih.2], le_rfl⟩

variable {m : ℕ}

private def testWeights (i : Fin m) (x : ℝ) (second : Bool) : Weights m
  | .inl j => (testPair i.val x second j.val).1
  | .inr (.inl j) => (testPair i.val x second j.val).2
  | .inr (.inr j) => testExtra i.val x second j.val

private theorem testBalanced (i : Fin m) (x : ℝ) (second : Bool) :
    BalancedAt (singleSlope i x) (testWeights i x second) := by
  intro j
  change LinkAt (singleSlope i x j) (testPair i.val x second j.val).1
    (testPair i.val x second j.val).2 (testPair i.val x second (j.val+1)).1
    (testPair i.val x second (j.val+1)).2 (testExtra i.val x second j.val)
  by_cases h : j = i
  · subst j
    rw [testPairStep, testPrefix i.val x second le_rfl]
    simp only [singleSlope, testExtra, ↓reduceIte]
    constructor <;> ring
  have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
  rw [testPairStep]
  simp only [singleSlope, h, testExtra, hne, ↓reduceIte]
  by_cases hs : second = true ∧ j.val = i.val + 1
  · rw [if_pos hs, if_pos hs, hs.2, testPairStep, if_pos rfl]
    constructor <;> dsimp <;> ring
  · rw [if_neg hs, if_neg hs]
    constructor <;> dsimp <;> ring

private theorem testNormalized (i : Fin m) {x : ℝ} (second : Bool)
    (hx : -1 ≤ x) (hx' : x ≤ 1) (hs : second = true → 0 ≤ x) :
    ∃ u, NormalAt (singleSlope i x) u ∧
      u (A i.castSucc) = 0 ∧ u (B i.castSucc) = 0 ∧ 0 < u (E i) ∧
      (0 < u (A i.succ) ↔ -1 < x) ∧ (0 < u (B i.succ) ↔ x < 1) ∧
      (∀ hi : i.val + 1 < m, second = true →
        u (E ⟨i.val+1,hi⟩) = 0 ∧ (0 < u (A (⟨i.val+1,hi⟩ : Fin m).succ) ↔ 0 < x)) := by
  let w := testWeights i x second
  have hp := testPairNonneg i.val x second hx hx' hs
  have hn : ∀ r, 0 ≤ w r := by
    rintro (j | j | j)
    · exact (hp j.val).1
    · exact (hp j.val).2
    · change 0 ≤ testExtra i.val x second j.val
      unfold testExtra
      split
      · exact zero_le_one
      · split
        · exact le_rfl
        · dsimp
          linarith only [(hp j.val).1, (hp j.val).2]
  have he : 0 < w (E i) := by
    change 0 < testExtra i.val x second i.val
    simp [testExtra]
  obtain ⟨u, hu, hrows⟩ := normalizeRaw w hn (testBalanced i x second) ⟨_, he⟩
  have pos (r) : 0 < u r ↔ 0 < w r := by
    have h := Finset.ext_iff.mp hrows r
    unfold rows at h
    simpa only [mem_filter, mem_univ, true_and] using h
  have zero (r) (hr : w r = 0) : u r = 0 := by
    exact le_antisymm (le_of_not_gt fun h => (pos r).mp h |>.ne' <| hr) (hu.1 r)
  refine ⟨u, hu, zero _ ?_, zero _ ?_, (pos _).mpr he, (pos _).trans ?_,
    (pos _).trans ?_, ?_⟩
  · exact congrArg Prod.fst (testPrefix i.val x second le_rfl)
  · exact congrArg Prod.snd (testPrefix i.val x second le_rfl)
  · change 0 < (testPair i.val x second (i.val+1)).1 ↔ -1 < x
    rw [testPairStep, if_pos rfl]
    dsimp
    constructor <;> intro <;> linarith
  · change 0 < (testPair i.val x second (i.val+1)).2 ↔ x < 1
    rw [testPairStep, if_pos rfl]
    dsimp
    constructor <;> intro <;> linarith
  · intro hi hsecond
    refine ⟨zero _ ?_, (pos _).trans ?_⟩
    · change testExtra i.val x second (i.val+1) = 0
      simp [testExtra, hsecond]
    · change 0 < (testPair i.val x second (i.val+1+1)).1 ↔ 0 < x
      simp [testPairStep, hsecond]

/-- Every tested slope between the two outer cuts admits the first test. -/
theorem outerWitness : OuterWitnessLaw := by
  intro m i x hx hx'
  obtain ⟨u, hu, ha, hb, he, hc, hd, _⟩ := testNormalized i false hx hx' (by simp)
  exact ⟨u, hu, ha, hb, he, hc, hd⟩

/-- At a nonterminal position the following block can test the middle cut. -/
theorem innerWitness : InnerWitnessLaw := by
  intro m i hi x hx hx'
  obtain ⟨u, hu, ha, hb, he, _, _, hs⟩ :=
    testNormalized i true (by linarith) hx' (fun _ => hx)
  exact ⟨u, hu, ha, hb, he, hs hi rfl⟩

end
end IntervalCertificates.Pentagons
