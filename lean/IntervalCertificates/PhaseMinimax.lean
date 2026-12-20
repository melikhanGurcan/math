import IntervalCertificates.PhaseSelection

namespace IntervalCertificates.Acoustic.Phase
noncomputable section
open Finset

variable {I : Type} {Q : ℝ → ℤ} (p q : I → ℝ) (F : Finset (Finset I))

theorem attainable {r : ℝ} {s t : ℝ} {S : Finset I} (hs : S.Nonempty)
    (g : Works Q p q S s t r) :
    ∃ n : ℕ, (n:ℝ) ≤ 4*r ∧ Works Q p q S s t (n/4) := by
  obtain ⟨i,hi,up⟩ := exists_max_image S (lag Q p q s t) hs
  obtain ⟨j,hj,lo⟩ := exists_min_image S (lag Q p q s t) hs
  let z := Q (q i+t) - Q (p i+s) - (Q (q j+t) - Q (p j+s))
  have eq : (z:ℝ) = lag Q p q s t i - lag Q p q s t j := by simp [z,lag]
  have nz : 0 ≤ z := by
    exact_mod_cast (show (0:ℝ) ≤ z by rw [eq];exact sub_nonneg.mpr (up j hj))
  have x : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg nz
  refine ⟨z.toNat,x.trans_le (eq.trans_le ((worksIff ..).mp g i hi j hj)),?_⟩
  apply (worksIff ..).mpr
  intro a ha b hb
  rw [x,eq]
  linarith [up a ha,lo b hb]

theorem finiteBudget (h : Nearest Q) (S : Finset I) (hs : S.Nonempty) :
    ∃ n : ℕ, ∀ s t, Works Q p q S s t (n/4) := by
  obtain ⟨u,hu,up⟩ := exists_max_image S (fun i => q i-p i) hs
  obtain ⟨l,hl,lo⟩ := exists_min_image S (fun i => q i-p i) hs
  obtain ⟨n,b⟩ := integerBox (q u-p u-(q l-p l)+2)
  refine ⟨n,(robust p q h ..).mpr ?_⟩
  intro i hi j hj
  have a := up i hi
  have d := lo j hj
  have c := (sandwich h p q i j).2
  linarith [(abs_le.mp b).2]

def Level (P : ℝ → Prop) (n : ℕ) := ∀ r, P r ↔ (n:ℝ) ≤ 4*r

theorem discreteLevel (P : ℝ → Prop) (seed : ∃ n : ℕ, P (n/4))
    (step : ∀ r, P r → ∀ n : ℕ, 4*r < n →
      ∀ R : ℝ, (n:ℝ)-1 ≤ 4*R → P R)
    (mono : ∀ r, P r → ∀ R, r ≤ R → P R)
    (pos : ∀ r, P r → 0 ≤ r) : ∃ n, Level P n := by
  classical
  let n := Nat.find seed
  refine ⟨n,fun r => ⟨fun h => ?_, fun a => mono _ (Nat.find_spec seed) _ (by linarith)⟩⟩
  by_contra! lt
  have hn : 0 < n := by
    by_contra! no
    have e := Nat.eq_zero_of_le_zero no
    rw [e,Nat.cast_zero] at lt
    linarith [pos r h]
  have small : n ≤ n-1 := Nat.find_min' seed (m:=n-1)
    (step r h n lt _ (by rw [Nat.cast_sub hn,Nat.cast_one];linarith))
  omega

theorem climb {S : Finset I} {s t r R : ℝ} (g : Works Q p q S s t r) (le : r ≤ R) :
    Works Q p q S s t R := by
  apply (worksIff ..).mpr
  intro i hi j hj
  linarith [(worksIff ..).mp g i hi j hj]

theorem roundDown {S : Finset I} (hs : S.Nonempty) {s t r R : ℝ}
    (g : Works Q p q S s t r) {n : ℕ} (lt : 4*r < n) (le : (n:ℝ)-1 ≤ 4*R) :
    Works Q p q S s t R := by
  obtain ⟨m,low,ok⟩ := attainable p q hs g
  have l : m < n := by exact_mod_cast low.trans_lt lt
  have j : (m:ℝ)+1 ≤ n := by exact_mod_cast l
  exact climb p q ok (by linarith)

theorem positive {S : Finset I} (hs : S.Nonempty) {s t r : ℝ}
    (g : Works Q p q S s t r) : 0 ≤ r := by
  obtain ⟨i,hi⟩ := hs
  linarith [(worksIff ..).mp g i hi i hi]

/-- Exact integer thresholds in span units. The radius at either
    threshold is obtained by dividing by four. -/
theorem minimax (h : Nearest Q) (seed : F.Nonempty) (all : ∀ S ∈ F, S.Nonempty) :
    ∃ a b, Level (Adaptive Q p q F) a ∧ Level (Committed Q p q F) b ∧
      a ≤ b ∧ b ≤ a+2 := by
  obtain ⟨S,u⟩ := seed
  obtain ⟨n,w⟩ := finiteBudget p q h S (all S u)
  have c : Committed Q p q F (n/4) := ⟨S,u,w⟩
  have e : ∃ a, Level (Adaptive Q p q F) a := by
    refine discreteLevel _ ⟨n,adapt p q F c⟩ ?_ ?_ ?_
    · intro r g k l R m s t
      obtain ⟨T,v,f⟩ := g s t
      exact ⟨T,v,roundDown p q (all T v) f l m⟩
    · intro r g R l s t
      obtain ⟨T,v,f⟩ := g s t
      exact ⟨T,v,climb p q f l⟩
    · intro r g
      obtain ⟨T,v,f⟩ := g 0 0
      exact positive p q (all T v) f
  have d : ∃ b, Level (Committed Q p q F) b := by
    refine discreteLevel _ ⟨n,c⟩ ?_ ?_ ?_
    · rintro r ⟨T,v,g⟩ k l R m
      exact ⟨T,v,fun s t => roundDown p q (all T v) (g s t) l m⟩
    · rintro r ⟨T,v,g⟩ R l
      exact ⟨T,v,fun s t => climb p q (g s t) l⟩
    · rintro r ⟨T,v,g⟩
      exact positive p q (all T v) (g 0 0)
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := d
  have l := (ha _).mp (adapt p q F ((hb ((b:ℝ)/4)).mpr (by linarith)))
  have y := (hb _).mp (commit p q F h _ ((ha ((a:ℝ)/4)).mpr (by linarith)))
  exact ⟨a,b,ha,hb,by exact_mod_cast (show (a:ℝ) ≤ b by linarith),
    by exact_mod_cast (show (b:ℝ) ≤ a+2 by linarith)⟩

end
end IntervalCertificates.Acoustic.Phase
