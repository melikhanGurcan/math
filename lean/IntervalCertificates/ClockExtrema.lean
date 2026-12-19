import IntervalCertificates.ClockSpectrum

/- Distinct exponent pairs count different families. The two largest
numbers have a difference independent of the number of clock paths. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

private theorem strictly {a b : ℕ} (h : a < b) : 2^a < (2:ℕ)^b := by
  have g := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  rw [pow_succ] at g
  have : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
  omega

theorem valueIff {i j m t : ℕ} (hi : 0 < i) (hj : 0 < j) :
    value (i,m) = value (j,t) ↔ i = j ∧ m = t := by
  refine ⟨?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  unfold value
  dsimp
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,← pow_add,← pow_add]
  intro e
  have lo {u v : ℕ} (p : 0 < u) : 2^v * 2 ≤ (2:ℕ)^(u+v) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := lo (v:=m) hi
  have b := lo (v:=t) hj
  have r : 0 < (2:ℕ)^m := Nat.pow_pos (by decide)
  have s : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
  have z : i+m = j+t := by
    rcases lt_trichotomy (i+m) (j+t) with h|h|h
    · have x := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      rw [pow_succ] at x
      omega
    · exact h
    · have x := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      rw [pow_succ] at x
      omega
  rw [z] at e a
  rcases lt_trichotomy m t with h|h|h
  · have := strictly h
    omega
  · omega
  · have := strictly h
    omega

theorem stableCard (hn : 3 ≤ n) :
    ((profiles n).image value).card = 23 := by
  have pos (u : ℕ × ℕ) (hu : u ∈ profiles n) : 0 < u.1 := by
    simp only [profiles,mem_union,mem_product,mem_singleton,mem_range] at hu
    omega
  have inj : Set.InjOn value ↑(profiles n) := by
    rintro ⟨i,m⟩ hi ⟨j,t⟩ hj e
    exact Prod.ext ((valueIff (pos _ hi) (pos _ hj)).mp e).1
      ((valueIff (pos _ hi) (pos _ hj)).mp e).2
  rw [card_image_of_injOn inj,profiles]
  repeat' rw [card_union_of_disjoint]
  · simp only [card_product,card_singleton,card_range]
  all_goals
    rw [disjoint_left]
    intro v h h'
    simp only [mem_union,mem_product,mem_singleton,mem_range] at h h'
    omega

theorem spectrumSizes (hn : 0 < n) :
    ((profiles n).image value).card = if n = 1 then 14 else if n = 2 then 19 else 23 := by
  by_cases e : n = 1
  · subst n
    decide +kernel
  by_cases f : n = 2
  · subst n
    decide +kernel
  rw [if_neg e,if_neg f]
  exact stableCard (by omega)

private theorem bounds {i m : ℕ} (him : i+m ≤ n+4) :
    value (i,m) ≤ 2^(n+5)-16 := by
  have w := Nat.pow_le_pow_right (show 0 < 2 by decide) him
  have e := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ n+4 by omega)
  have g : (2:ℕ)^4 = 16 := by decide
  change (2^i - 1) * 2^m ≤ 2^((n+4)+1) - 16
  rw [Nat.sub_mul,one_mul,← pow_add,pow_succ]
  exact (Nat.sub_le _ _).trans (w.trans (Nat.le_sub_of_add_le (by rw [Nat.mul_two]; exact Nat.add_le_add_left (g ▸ e) _)))

theorem extremes (hn : 0 < n) :
    Possible n (2^(n+5)-8) ∧ Possible n (2^(n+5)-16) ∧
      ∀ k, Possible n k → k = 2^(n+5)-8 ∨ k ≤ 2^(n+5)-16 := by
  have top : value (n+2,3) = 2^(n+5)-8 := by
    change (2^(n+2)-1)*2^3 = _
    rw [Nat.sub_mul,one_mul,← pow_add]
    rfl
  have second : value (n+1,4) = 2^(n+5)-16 := by
    change (2^(n+1)-1)*2^4 = _
    rw [Nat.sub_mul,one_mul,← pow_add]
    rfl
  refine ⟨(spectrum _ _).mpr (mem_image.mpr ⟨_,?_,top⟩),
    (spectrum _ _).mpr (mem_image.mpr ⟨_,?_,second⟩),?_⟩
  · simp [profiles]
  · simp [profiles]
  intro k hk
  obtain ⟨⟨i,m⟩,h,rfl⟩ := mem_image.mp ((spectrum _ _).mp hk)
  simp only [profiles,mem_union,mem_product,mem_singleton,mem_range] at h
  by_cases t : i = n+2 ∧ m = 3
  · rw [t.1,t.2]
    exact .inl top
  by_cases u : i = n+1 ∧ m = 4
  · rw [u.1,u.2]
    exact .inr second.le
  exact .inr (bounds (by omega))

end
end IntervalCertificates.Axis.DelayBox.Count.Clock
