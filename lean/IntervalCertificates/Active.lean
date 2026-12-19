import IntervalCertificates.AxisDiagram
import IntervalCertificates.Tight

/- A rational primal witness at a breakpoint removes all strictly slack
   coordinates from every normalized optimal multiplier there. -/
namespace IntervalCertificates.Axis
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

abbrev reaches (t r : ℝ) (u : Fin 26 → ℝ) :=
  matchingDual (realRows sharedRows) (sharedRhs t) (castVec sharedW) r u

def confined (t r : ℝ) (s : Fin 26 → Bool) : Prop :=
  ∀ u, reaches t r u → ∀ i, s i = false → u i = 0

private theorem confine (t r : ℚ) (s : Fin 26 → Bool) (x : Fin 6 → ℚ)
    (ok : 0 ≤ r ∧ ∀ i, dot (sharedRows i) x ≤ sharedB t i + r * sharedW i ∧
       (s i = false → dot (sharedRows i) x < sharedB t i + r * sharedW i)) :
    confined t r s := by
  have f : Feasible sharedRows (sharedB t) sharedW r x := ⟨ok.1,fun i => (ok.2 i).1⟩
  intro u du i hi
  unfold reaches at du
  rw [← sharedRhsCast] at du
  apply Room.strictRowZero du (castFeasible.mpr f)
  unfold realRows
  rw [castDot]
  unfold castVec
  exact_mod_cast (ok.2 i).2 hi

theorem chordEnds {a b p q t r : ℝ} {k₁ k₂ : ℕ}
    (ha : sharedAt a p k₁) (hb : sharedAt b q k₂) (lo : a < t) (hi : t < b)
    (aff : ∀ z : ℝ, (1-z)*a+z*b = t → (1-z)*p+z*q = r)
    {u : Fin 26 → ℝ} (hu : reaches t r u) : reaches a p u ∧ reaches b q u := by
  obtain ⟨z,l,h,e⟩ := chordParameters lo hi
  obtain ⟨x,hx⟩ := ha.1
  obtain ⟨y,hy⟩ := hb.1
  apply (chordDualIff hx.1 hy.1 l h u).mp
  rw [sharedRhsMix,aff z e,e]
  exact hu

def keep0 : Fin 26 → Bool := ![false, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false]

theorem bound0 : confined (-45) (10) keep0 := by
  have v := confine (-45) (10) keep0 ![10, 9, -8, -5, -7, 9] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep1 : Fin 26 → Bool := ![false, true, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false]

theorem bound1 : confined (-27) (34/7) keep1 := by
  have v := confine (-27) (34/7) keep1 ![10, 18, 115/14, -5, -7, -27/7] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep2 : Fin 26 → Bool := ![false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false]

theorem bound2 : confined (-50/3) (11/5) keep2 := by
  have v := confine (-50/3) (11/5) keep2 ![10, 18, 214/15, -5, -74/15, -37/5] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep3 : Fin 26 → Bool := ![false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false]

theorem bound3 : confined (-340/27) (11/9) keep3 := by
  have v := confine (-340/27) (11/9) keep3 ![10, 18, 394/27, -5, -98/27, -71/9] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep4 : Fin 26 → Bool := ![false, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, true]

theorem bound4 : confined (-21/2) (29/34) keep4 := by
  have v := confine (-21/2) (29/34) keep4 ![10, 193/17, 737/68, -5, -69/34, -109/17] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep5 : Fin 26 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true, false, true, false, true]

theorem bound5 : confined (-14/3) (1/6) keep5 := by
  have v := confine (-14/3) (1/6) keep5 ![85/12, 31/4, 31/4, -25/12, -1, -11/3] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep6 : Fin 26 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true, false, true, true, false]

theorem bound6 : confined (-61/15) (7/60) keep6 := by
  have v := confine (-61/15) (7/60) keep6 ![793/120, 331/40, 63/8, -193/120, -11/10, -52/15] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep7 : Fin 26 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, false, true, true, false]

theorem bound7 : confined (-23/6) (7/60) keep7 := by
  have v := confine (-23/6) (7/60) keep7 ![793/120, 331/40, 63/8, -193/120, -11/10, -52/15] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep8 : Fin 26 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false]

theorem bound8 : confined (20/3) (7/6) keep8 := by
  have v := confine (20/3) (7/6) keep8 ![-13/6, -17/6, -11/6, 0, 1, 5/3] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep9 : Fin 26 → Bool := ![true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, true, false]

theorem bound9 : confined (39/2) (91/34) keep9 := by
  have v := confine (39/2) (91/34) keep9 ![-10, -207/17, -683/68, 5, 111/34, 131/17] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep10 : Fin 26 → Bool := ![true, false, true, false, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, false, false]

theorem bound10 : confined (64/3) (3) keep10 := by
  have v := confine (64/3) (3) keep10 ![-10, -18, -40/3, 5, 14/3, 9] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep11 : Fin 26 → Bool := ![true, false, true, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false]

theorem bound11 : confined (229/8) (19/4) keep11 := by
  have v := confine (229/8) (19/4) keep11 ![-10, -18, -51/4, 5, 7, 65/8] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

def keep12 : Fin 26 → Bool := ![true, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false]

theorem bound12 : confined (263/5) (58/5) keep12 := by
  have v := confine (263/5) (58/5) keep12 ![-10, -4, 48/5, 5, 7, -9] (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg] at v
  simpa only [neg_div] using v

end
end IntervalCertificates.Axis
