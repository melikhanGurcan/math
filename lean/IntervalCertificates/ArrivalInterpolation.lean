import IntervalCertificates.ArrivalGrid

/- Rescale a quarter point to every grid with denominator 2m, m ≥ 2.
   The map on numerators is strictly increasing, odd, and commutes with
   whole-unit translations. This suffices for both diagonal directions. -/
namespace IntervalCertificates.Acoustic.Arrival
noncomputable section
set_option maxHeartbeats 900000

private def bend (m z : ℤ) : ℤ :=
  2*m*(z/4) + if z%4 = 0 then 0 else if z%4 = 1 then 1 else
    if z%4 = 2 then m else 2*m-1

private theorem shift (m z k : ℤ) : bend m (z+4*k) = bend m z + 2*m*k := by
  unfold bend
  rw [Int.add_mul_ediv_left _ _ (by decide), Int.add_mul_emod_self_left]
  ring

private theorem oddBend (m z : ℤ) : bend m (-z) = -bend m z := by
  have h := Int.emod_add_mul_ediv z 4
  have s : z%4 = 0 ∨ z%4 = 1 ∨ z%4 = 2 ∨ z%4 = 3 := by omega
  rw [← h, show -(z%4+4*(z/4)) = -(z%4)+4*(-(z/4)) by ring, shift, shift]
  rcases s with e | e | e | e <;> rw [e] <;> norm_num [bend] <;> ring

private theorem bendMono {m : ℤ} (hm : 2 ≤ m) : StrictMono (bend m) := by
  apply strictMono_int_of_lt_succ
  intro z
  have h := Int.emod_add_mul_ediv z 4
  have s : z%4 = 0 ∨ z%4 = 1 ∨ z%4 = 2 ∨ z%4 = 3 := by omega
  rw [← h, add_right_comm, shift, shift]
  apply add_lt_add_right
  rcases s with e | e | e | e <;> rw [e] <;> norm_num [bend] <;> omega

private theorem atLevel {m : ℤ} (hm : 2 ≤ m) (z t k : ℤ) :
    (((z:ℝ)/4 - t/4 ≤ k) ↔
      ((bend m z:ℝ)/(2*m) - (bend m t:ℝ)/(2*m) ≤ k)) ∧
    (((k:ℝ) ≤ z/4 - t/4) ↔
      ((k:ℝ) ≤ (bend m z:ℝ)/(2*m) - (bend m t:ℝ)/(2*m))) := by
  have p : 0 < 2*(m:ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  have up : ((z:ℝ) ≤ t + 4*k) ↔
      ((bend m z:ℝ) ≤ bend m t + 2*m*k) := by
    have hz := (bendMono hm).le_iff_le (a:=z) (b:=t+4*k)
    rw [shift] at hz
    exact_mod_cast hz.symm
  have lo : ((t:ℝ) + 4*k ≤ z) ↔
      ((bend m t:ℝ) + 2*m*k ≤ bend m z) := by
    have hz := (bendMono hm).le_iff_le (a:=t+4*k) (b:=z)
    rw [shift] at hz
    exact_mod_cast hz.symm
  rw [←sub_div, ←sub_div, div_le_iff₀ p, le_div_iff₀ p]
  exact ⟨⟨fun h => by linarith [up.mp (by linarith)],
          fun h => by linarith [up.mpr (by linarith)]⟩,
         ⟨fun h => by linarith [lo.mp (by linarith)],
          fun h => by linarith [lo.mpr (by linarith)]⟩⟩

private theorem rescale {m : ℤ} (hm : 2 ≤ m) (i j : ℤ) :
    Grid.Aligned (i/4) (j/4) ((bend m i:ℝ)/(2*m)) ((bend m j:ℝ)/(2*m)) := by
  have a (k : ℤ) := atLevel hm i 0 k
  have b (k : ℤ) := atLevel hm j 0 k
  have s (k : ℤ) := atLevel hm i (-j) k
  have t (k : ℤ) := atLevel hm i j k
  have z : bend m 0 = 0 := by norm_num [bend]
  simp only [z, Int.cast_zero, zero_div, sub_zero] at a b
  simp only [oddBend, Int.cast_neg, neg_div, sub_neg_eq_add] at s
  exact ⟨⟨fun k => ⟨(a k).1.mp,(a k).2.mp⟩,fun k => ⟨(b k).1.mp,(b k).2.mp⟩,
          fun k => ⟨(s k).1.mp,(s k).2.mp⟩,fun k => ⟨(t k).1.mp,(t k).2.mp⟩⟩,
         ⟨fun k => ⟨(a k).1.mpr,(a k).2.mpr⟩,fun k => ⟨(b k).1.mpr,(b k).2.mpr⟩,
          fun k => ⟨(s k).1.mpr,(s k).2.mpr⟩,fun k => ⟨(t k).1.mpr,(t k).2.mpr⟩⟩⟩

/-- A single representative preserves all four-arrival feasibility tests
    simultaneously, for arbitrary integral data in the same time unit. -/
def Universal (N : ℕ) : Prop :=
  ∀ (W c : ℝ) (l r p q : ℤ), l ≤ W ∧ W ≤ r → p ≤ c ∧ c ≤ q →
    ∃ i j : ℤ, (l ≤ (i:ℝ)/N ∧ (i:ℝ)/N ≤ r) ∧ (p ≤ (j:ℝ)/N ∧ (j:ℝ)/N ≤ q) ∧
      ∀ x ε a b d f : ℤ, (∃ e, Fits W c x ε a b d f e) ↔
        ∃ t : ℤ, Fits (i/(N:ℝ)) (j/(N:ℝ)) x ε a b d f (t/(N:ℝ))

theorem evenSamples {m : ℕ} (hm : 2 ≤ m) : Universal (2*m) := by
  intro W c l r p q hw hc
  obtain ⟨i,j,h,g⟩ := Grid.quarterGrid (x:=W) (y:=c) ⟨l,r,hw⟩ ⟨p,q,hc⟩
  have u : Grid.Aligned (i/4) (j/4) ((bend m i:ℝ)/((2*m:ℕ):ℝ))
      ((bend m j:ℝ)/((2*m:ℕ):ℝ)) := by
    push_cast
    exact rescale (by exact_mod_cast hm) i j
  obtain ⟨s,t⟩ := u
  refine ⟨_,_,⟨(s.1 l).2 ((h.1 l).2 hw.1),(s.1 r).1 ((h.1 r).1 hw.2)⟩,
         ⟨(s.2.1 p).2 ((h.2.1 p).2 hc.1),(s.2.1 q).1 ((h.2.1 q).1 hc.2)⟩, ?_⟩
  intro x ε a b d f
  exact ⟨fun z => replay (by omega) _ _ _ _ _ _ _ _ <|
           transfer s _ _ _ _ _ _ (transfer h _ _ _ _ _ _ z),
         fun ⟨_,z⟩ => transfer g _ _ _ _ _ _ <| transfer t _ _ _ _ _ _ ⟨_,z⟩⟩

end
end IntervalCertificates.Acoustic.Arrival
