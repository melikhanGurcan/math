import IntervalCertificates.ArrivalInterpolation

namespace IntervalCertificates.Acoustic.Arrival
noncomputable section
set_option maxHeartbeats 2800000

/-- Four assignments at a common setting force both half levels.
    Odd denominators already fail when only positive tests are retained. -/
theorem forcedHalf {W c : ℝ}
    (a : ∃ e, Fits W c 2 1 99 146 100 147 e)
    (b : ∃ e, Fits W c 7 1 201 237 199 235 e)
    (d : ∃ e, Fits W c 12 1 300 326 301 326 e)
    (f : ∃ e, Fits W c 17 1 401 418 399 417 e) :
    W = 101/2 ∧ c = 1/2 := by
  have lo := (abs_le.mp (bands_of_fits a.choose_spec).2.2.2.2.1).1
  have hi := (abs_le.mp (bands_of_fits b.choose_spec).2.2.2.2.1).2
  have top := (abs_le.mp (bands_of_fits d.choose_spec).2.2.2.2.2).2
  have bot := (abs_le.mp (bands_of_fits f.choose_spec).2.2.2.2.2).1
  exact ⟨by linarith, by linarith⟩

theorem evenNecessary {N : ℕ} (hp : 0 < N) (h : Universal N) : N%2 = 0 := by
  obtain ⟨i,j,_,_,s⟩ := h (101/2) (1/2) 50 51 0 1 (by norm_num) (by norm_num)
  have t (x a b d f : ℤ) (e : ℝ) (hit : Fits (101/2) (1/2) x 1 a b d f e) :
      ∃ y, Fits (i/(N:ℝ)) (j/(N:ℝ)) x 1 a b d f y := by
    have u := (s x 1 a b d f).mp
    norm_num only [Int.cast_one] at u
    obtain ⟨k,hk⟩ := u ⟨e,hit⟩
    exact ⟨_,hk⟩
  have ha := t 2 99 146 100 147 98 (by norm_num [Fits])
  have hb := t 7 201 237 199 235 193 (by norm_num [Fits])
  have hd := t 12 300 326 301 326 (577/2) (by norm_num [Fits])
  have hf := t 17 401 418 399 417 (767/2) (by norm_num [Fits])
  norm_num only [Int.cast_ofNat] at ha hb hd hf
  have hj := (forcedHalf ha hb hd hf).2
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_eq_iff hn] at hj
  have h' : 2*j = (N:ℤ) := by
    exact_mod_cast (show 2*(j:ℝ) = N by linarith)
  omega

private theorem halfBounds (z t : ℤ) :
    |(z:ℝ)/2 - t| ≤ 2 ↔ 2*t-4 ≤ z ∧ z ≤ 2*t+4 := by
  rw [abs_le]
  have h : -2 ≤ (z:ℝ)/2 - t ∧ (z:ℝ)/2 - t ≤ 2 ↔
      2*(t:ℝ)-4 ≤ z ∧ (z:ℝ) ≤ 2*t+4 :=
    ⟨fun ⟨_,_⟩ => ⟨by linarith, by linarith⟩,fun ⟨_,_⟩ => ⟨by linarith, by linarith⟩⟩
  rw [h]
  exact_mod_cast Iff.rfl

private theorem halfBands (i j x b f : ℤ) :
    Bands (i/2) (j/2) x 1 30 b 29 f ↔
      (2*(b-30+2*x)-4 ≤ i ∧ i ≤ 2*(b-30+2*x)+4) ∧
      (2*(f-29+2*x)-4 ≤ i ∧ i ≤ 2*(f-29+2*x)+4) ∧
      (-4 ≤ j ∧ j ≤ 4) ∧
      (2*(f-b+1)-4 ≤ j ∧ j ≤ 2*(f-b+1)+4) ∧
      (2*(f-30+2*x+1)-4 ≤ i+j ∧ i+j ≤ 2*(f-30+2*x+1)+4) ∧
      (2*(b-29+2*x-1)-4 ≤ i-j ∧ i-j ≤ 2*(b-29+2*x-1)+4) := by
  unfold Bands
  rw [mul_one, ←add_div, ←sub_div]
  have a := halfBounds i (b-30+2*x)
  have g := halfBounds i (f-29+2*x)
  have d := halfBounds j 0
  have e := halfBounds j (f-b+1)
  have h := halfBounds (i+j) (f-30+2*x+1)
  have k := halfBounds (i-j) (b-29+2*x-1)
  push_cast at a g e h k
  rw [a,g,e,h,k]
  norm_num at d
  norm_num
  rw [d]
  intros
  exact Iff.rfl

/-- One positive and four negative tests from a five-site catalogue
    distinguish the quarter step from every half step. -/
theorem halfCollision (i j : ℤ) (hi : (i:ℝ)/2 ≤ 20)
    (g : Bands (i/2) (j/2) 5 1 30 39 29 38) :
    Bands (i/2) (j/2) 6 1 30 36 29 35 ∨
    Bands (i/2) (j/2) 6 1 30 36 29 38 ∨
    Bands (i/2) (j/2) 6 1 30 39 29 35 ∨
    Bands (i/2) (j/2) 6 1 30 39 29 38 := by
  have a := halfBands i j 5 39 38
  have b := halfBands i j 6 36 35
  have c := halfBands i j 6 36 38
  have d := halfBands i j 6 39 35
  have e := halfBands i j 6 39 38
  norm_num only [Int.cast_ofNat] at a b c d e
  rw [a] at g
  rw [b,c,d,e]
  have u : i ≤ 40 := by exact_mod_cast (show (i:ℝ) ≤ 40 by linarith)
  omega

theorem halfInsufficient : ¬Universal 2 := by
  intro h
  obtain ⟨i,j,a,_,s⟩ := h (75/4) (-(3/2)) 15 20 (-2) 2 (by norm_num) (by norm_num)
  norm_num only [Int.cast_ofNat, Nat.cast_ofNat] at a s
  have eq (x b f : ℤ) :
      Bands (75/4) (-(3/2)) x 1 30 b 29 f ↔ Bands (i/2) (j/2) x 1 30 b 29 f := by
    have t := s x 1 30 b 29 f
    have p := replay (N:=2) (by decide) i j x 1 30 b 29 f
    norm_num only [Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat] at t p
    rw [← fits_iff _ _ _ _ _ _ _ _ (by norm_num), ← fits_iff _ _ _ _ _ _ _ _ (by norm_num)]
    exact ⟨fun z => let ⟨_,w⟩ := t.mp z; ⟨_,w⟩, fun z => t.mpr (p z)⟩
  have z := eq 5 39 38
  have b := eq 6 36 35
  have c := eq 6 36 38
  have d := eq 6 39 35
  have f := eq 6 39 38
  norm_num only [Int.cast_ofNat] at z b c d f
  have cols := halfCollision i j a.2 (z.mp (by norm_num [Bands]))
  rw [← b, ← c, ← d, ← f] at cols
  norm_num [Bands] at cols

theorem denominatorCriterion {N : ℕ} (hp : 0 < N) :
    Universal N ↔ N%2 = 0 ∧ 4 ≤ N := by
  constructor
  · intro h
    have ev := evenNecessary hp h
    have bad : N ≠ 2 := by rintro rfl; exact halfInsufficient h
    exact ⟨ev,by omega⟩
  · rintro ⟨ev,lo⟩
    obtain ⟨m,rfl⟩ : ∃ m, N = 2*m := ⟨N/2,by omega⟩
    exact evenSamples (by omega)

end
end IntervalCertificates.Acoustic.Arrival
