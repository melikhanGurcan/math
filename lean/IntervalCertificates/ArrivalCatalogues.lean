import IntervalCertificates.ArrivalDenominator

/- Denominator necessity even when only the signature of a single
   physical catalogue is requested, with unrestricted emissions. -/
namespace IntervalCertificates.Acoustic.Arrival
noncomputable section
set_option maxHeartbeats 2000000

def Separated (ε : ℤ) (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → a + 2*ε < b

def Physical (l ε : ℤ) (X A B : Finset ℤ) : Prop :=
  0 < ε ∧ (∀ x ∈ X, 1 < x ∧ 2*ε < l-2*x) ∧ Separated ε A ∧ Separated ε B

def Preserves (N : ℕ) : Prop :=
  ∀ (W c : ℝ) (l r p q ε : ℤ) (X A B : Finset ℤ),
    Physical l ε X A B → l ≤ W ∧ W ≤ r → p ≤ c ∧ c ≤ q →
    ∃ i j : ℤ, (l ≤ (i:ℝ)/N ∧ (i:ℝ)/N ≤ r) ∧ (p ≤ (j:ℝ)/N ∧ (j:ℝ)/N ≤ q) ∧
      ∀ x ∈ X, ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ B, ∀ f ∈ B,
        (∃ e, Fits W c x ε a b d f e) ↔ ∃ t, Fits (i/(N:ℝ)) (j/(N:ℝ)) x ε a b d f t

theorem physicalSuffices {N : ℕ} (h : Universal N) (hp : 0 < N) : Preserves N := by
  intro W c l r p q ε X A B _ hw hc
  obtain ⟨i,j,u,v,s⟩ := h W c l r p q hw hc
  refine ⟨i,j,u,v,?_⟩
  intro x _ a _ b _ d _ f _
  rw [s x ε a b d f]
  exact ⟨fun ⟨_,t⟩ => ⟨_,t⟩, replay hp i j x ε a b d f⟩

theorem fourPairTest {N : ℕ} (hp : 0 < N) (h : Preserves N) : N%2 = 0 := by
  let X : Finset ℤ := {2,7,12,17}
  let A : Finset ℤ := {99,146,201,237,300,326,401,418}
  let B : Finset ℤ := {100,147,199,235,301,326,399,417}
  have phy : Physical 50 1 X A B := by unfold Physical Separated X A B; decide +kernel
  obtain ⟨i,j,_,_,s⟩ := h (101/2) (1/2) 50 51 0 1 1 X A B phy
    (by norm_num) (by norm_num)
  have a := s 2 (by decide) 99 (by decide) 146 (by decide)
    100 (by decide) 147 (by decide)
  have b := s 7 (by decide) 201 (by decide) 237 (by decide)
    199 (by decide) 235 (by decide)
  have d := s 12 (by decide) 300 (by decide) 326 (by decide)
    301 (by decide) 326 (by decide)
  have f := s 17 (by decide) 401 (by decide) 418 (by decide)
    399 (by decide) 417 (by decide)
  norm_num only [Int.cast_ofNat,Int.cast_one] at a b d f
  have hj := (forcedHalf (a.mp ⟨98,by norm_num [Fits]⟩)
    (b.mp ⟨193,by norm_num [Fits]⟩) (d.mp ⟨577/2,by norm_num [Fits]⟩)
    (f.mp ⟨767/2,by norm_num [Fits]⟩)).2
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_eq_iff hn] at hj
  have h' : 2*j = (N:ℤ) := by
    exact_mod_cast (show 2*(j:ℝ) = N by linarith)
  omega

theorem fiveSiteTest : ¬Preserves 2 := by
  let X : Finset ℤ := {2,3,4,5,6}
  let A : Finset ℤ := {30,33,36,39}
  let B : Finset ℤ := {29,32,35,38}
  have phy : Physical 15 1 X A B := by unfold Physical Separated X A B; decide +kernel
  intro h
  obtain ⟨i,j,a,_,s⟩ := h (75/4) (-(3/2)) 15 20 (-2) 2 1 X A B phy
    (by norm_num) (by norm_num)
  have eq (x b f : ℤ) (hx : x ∈ X) (hb : b ∈ A) (hf : f ∈ B) :
      Bands (75/4) (-(3/2)) x 1 30 b 29 f ↔ Bands (i/2) (j/2) x 1 30 b 29 f := by
    have t := s x hx 30 (by decide) b hb 29 (by decide) f hf
    norm_num only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one] at t
    rw [← fits_iff _ _ _ _ _ _ _ _ (by norm_num), ← fits_iff _ _ _ _ _ _ _ _ (by norm_num)]
    exact t
  have z := eq 5 39 38 (by decide) (by decide) (by decide)
  have b := eq 6 36 35 (by decide) (by decide) (by decide)
  have c := eq 6 36 38 (by decide) (by decide) (by decide)
  have d := eq 6 39 35 (by decide) (by decide) (by decide)
  have f := eq 6 39 38 (by decide) (by decide) (by decide)
  norm_num only [Int.cast_ofNat, Nat.cast_ofNat] at a z b c d f
  have cols := halfCollision i j a.2 (z.mp (by norm_num [Bands]))
  rw [← b, ← c, ← d, ← f] at cols
  norm_num [Bands] at cols

/-- Restricting to separated windows and physically ordered sites,
    while allowing arbitrary real emission times, gives the same cutoff. -/
theorem physicalCriterion {N : ℕ} (hp : 0 < N) :
    Preserves N ↔ N%2 = 0 ∧ 4 ≤ N := by
  constructor
  · intro h
    have ev := fourPairTest hp h
    have bad : N ≠ 2 := by rintro rfl; exact fiveSiteTest h
    exact ⟨ev,by omega⟩
  · exact fun h => physicalSuffices ((denominatorCriterion hp).mpr h) hp

end
end IntervalCertificates.Acoustic.Arrival
