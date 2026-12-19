import IntervalCertificates.ArrivalBands

namespace IntervalCertificates.Acoustic.Arrival
noncomputable section

variable {W c u v : ℝ}

private theorem bandTransfer {p q : ℝ} (h : Grid.Keeps p q) (k r : ℤ)
    (t : |p-k| ≤ 2*(r:ℝ)) : |q-k| ≤ 2*(r:ℝ) := by
  rw [abs_le] at *
  have lo := (h (k-2*r)).2
  have hi := (h (k+2*r)).1
  push_cast at lo hi
  exact ⟨by linarith [lo (by linarith)], by linarith [hi (by linarith)]⟩

/-- Simultaneous transfer for all site and label choices with integral data.
    The same new wall and clock serve all sites. -/
theorem transfer (h : Grid.Strips W c u v) (x ε a b d f : ℤ) :
    (∃ e, Fits W c x ε a b d f e) → ∃ t, Fits u v x ε a b d f t := by
  rintro ⟨e,he⟩
  obtain ⟨ab,df,ad,bf,af,bd⟩ := bands_of_fits he
  have r : 0 ≤ (ε:ℝ) := (abs_nonneg _).trans he.1
  apply (fits_iff _ _ _ _ _ _ _ _ r).mpr
  obtain ⟨hw,hc,hp,hm⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have g := bandTransfer hw (b-a+2*x) ε
    push_cast at g
    exact g ab
  · have g := bandTransfer hw (f-d+2*x) ε
    push_cast at g
    exact g df
  · have g := bandTransfer hc (d-a+1) ε
    push_cast at g
    exact g ad
  · have g := bandTransfer hc (f-b+1) ε
    push_cast at g
    exact g bf
  · have g := bandTransfer hp (f-a+2*x+1) ε
    push_cast at g
    exact g af
  · have g := bandTransfer hm (b-d+2*x-1) ε
    push_cast at g
    exact g bd

private theorem scaledMax {n : ℝ} {a b : ℝ}
    (ha : ∃ i : ℤ, n*a = i) (hb : ∃ i : ℤ, n*b = i) :
    ∃ i : ℤ, n*max a b = i := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem scaleFirst {N : ℕ} (i j x ε a b d f : ℤ) :
    ∃ t : ℤ, (N:ℝ) * first (i/(N:ℝ)) (j/(N:ℝ)) x ε a b d f = t := by
  by_cases h : N = 0
  · exact ⟨0,by simp [h]⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast h
  have hi : (N:ℝ)*((i:ℝ)/N) = i := mul_div_cancel₀ _ hn
  have hj : (N:ℝ)*((j:ℝ)/N) = j := mul_div_cancel₀ _ hn
  apply scaledMax <;> apply scaledMax
  · refine ⟨N*(a-x-ε), ?_⟩
    push_cast
    ring
  · refine ⟨N*(b+x-ε)-i, ?_⟩
    push_cast
    linarith
  · refine ⟨N*(d-x+1-ε)-j, ?_⟩
    push_cast
    linarith
  · refine ⟨N*(f+x+1-ε)-i-j, ?_⟩
    push_cast
    linarith

/-- At a grid setting the earliest feasible emission is on the same grid. -/
theorem replay {N : ℕ} (hn : 0 < N) (i j x ε a b d f : ℤ)
    (h : ∃ e, Fits (i/(N:ℝ)) (j/(N:ℝ)) x ε a b d f e) :
    ∃ t : ℤ, Fits (i/(N:ℝ)) (j/(N:ℝ)) x ε a b d f (t/(N:ℝ)) := by
  obtain ⟨e,he⟩ := h
  have nz : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨t,ht⟩ := scaleFirst (N:=N) i j x ε a b d f
  refine ⟨t, ?_⟩
  rw [← ht, mul_div_cancel_left₀ _ nz]
  exact first_fits ((abs_nonneg _).trans he.1) (bands_of_fits he)

/-- A single half-step setting preserves every fitting assignment,
    not necessarily the exclusion of other assignments. -/
theorem halfAssignments (l r p q : ℤ) (hw : l ≤ W ∧ W ≤ r) (hc : p ≤ c ∧ c ≤ q) :
    ∃ i j : ℤ, (l ≤ (i:ℝ)/2 ∧ (i:ℝ)/2 ≤ r) ∧ (p ≤ (j:ℝ)/2 ∧ (j:ℝ)/2 ≤ q) ∧
      ∀ x ε a b d f : ℤ, (∃ e, Fits W c x ε a b d f e) →
        ∃ t : ℤ, Fits (i/2) (j/2) x ε a b d f (t/2) := by
  obtain ⟨i,j,h⟩ := Grid.halfGrid (x:=W) (y:=c) ⟨l,r,hw⟩ ⟨p,q,hc⟩
  refine ⟨i,j,⟨(h.1 l).2 hw.1,(h.1 r).1 hw.2⟩,
         ⟨(h.2.1 p).2 hc.1,(h.2.1 q).1 hc.2⟩, ?_⟩
  intro x ε a b d f hit
  have g := replay (N:=2) (by decide) i j x ε a b d f
  norm_num only [Nat.cast_ofNat] at g
  exact g (transfer h _ _ _ _ _ _ hit)

/-- A quarter step also preserves the impossibility of each assignment. -/
theorem quarterSignatures (l r p q : ℤ) (hw : l ≤ W ∧ W ≤ r) (hc : p ≤ c ∧ c ≤ q) :
    ∃ i j : ℤ, (l ≤ (i:ℝ)/4 ∧ (i:ℝ)/4 ≤ r) ∧ (p ≤ (j:ℝ)/4 ∧ (j:ℝ)/4 ≤ q) ∧
      ∀ x ε a b d f : ℤ, (∃ e, Fits W c x ε a b d f e) ↔
        ∃ t : ℤ, Fits (i/4) (j/4) x ε a b d f (t/4) := by
  obtain ⟨i,j,h,g⟩ := Grid.quarterGrid (x:=W) (y:=c) ⟨l,r,hw⟩ ⟨p,q,hc⟩
  refine ⟨i,j,⟨(h.1 l).2 hw.1,(h.1 r).1 hw.2⟩,
         ⟨(h.2.1 p).2 hc.1,(h.2.1 q).1 hc.2⟩, ?_⟩
  intro x ε a b d f
  have a' := replay (N:=4) (by decide) i j x ε a b d f
  norm_num only [Nat.cast_ofNat] at a'
  exact ⟨fun t => a' (transfer h _ _ _ _ _ _ t),
         fun ⟨_,t⟩ => transfer g _ _ _ _ _ _ ⟨_,t⟩⟩

end
end IntervalCertificates.Acoustic.Arrival
