import IntervalCertificates.PrescribedEncoding

namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton
noncomputable section
variable {m k : ℕ} {P : ℕ → Prop}

/-- The slope word realizes both spectra with the same input data. -/
def Realizes (t : Fin m → ℝ) (P : ℕ → Prop) : Prop :=
  counts (NormalAt t) = P ∧ counts (IrredAt t) = P

theorem realizeWord {w : Word m} (h : Guarded w P) : Realizes (slope ∘ w) P := by
  have complete : ∀ n, P n → counts (IrredAt (slope ∘ w)) n := by
    intro n e
    apply extract
    rw [realized]
    exact h.start n e
  have sound : ∀ n, counts (NormalAt (slope ∘ w)) n → P n := by
    rw [routes,realized]
    rintro n ⟨i,e⟩
    exact (h.exactRange _ _ e).2
  have sub : ∀ n, counts (IrredAt (slope ∘ w)) n → counts (NormalAt (slope ∘ w)) n :=
    fun _ ⟨u,e,h⟩ => ⟨u,e.1,h⟩
  exact ⟨funext fun n => propext ⟨sound n,fun p => sub n (complete n p)⟩,
    funext fun n => propext ⟨fun p => sound n (sub n p),complete n⟩⟩

/-- This upper bound holds at every longer length as well. -/
theorem prescribe (pos : 1 ≤ k) (b : Bounded P k) (len : 2*k+k%2 ≤ m) :
    ∃ w : Word m, Realizes (slope ∘ w) P := by
  obtain ⟨w,h⟩ := guardedWord pos b
  obtain ⟨u,g⟩ := padding h len
  exact ⟨u,realizeWord g⟩

theorem singletonLower {t : Fin m → ℝ}
    (h : counts (NormalAt t) = (fun i => i = k) ∨
      counts (IrredAt t) = (fun i => i = k)) : 2*k+k%2 ≤ m := by
  have a : Least (counts (NormalAt t)) k := by
    have e : Least (fun i => i = k) k := ⟨rfl,fun _ h => h.ge⟩
    rcases h with h|h
    · rw [h]; exact e
    · apply minimalCount.mpr
      rw [h]; exact e
  exact (realThreshold m k).mp ⟨t,k,a,minimalCount.mp a,le_rfl⟩

/-- Sharp common length for arbitrary subsets of 1,...,k, even if
    both spectra must coincide for each prescribed subset. -/
theorem universalIff (m k : ℕ) (pos : 1 ≤ k) :
    (∀ T, Bounded T k → ∃ t : Fin m → ℝ, Realizes t T) ↔ 2*k+k%2 ≤ m := by
  constructor
  · intro all
    obtain ⟨t,h⟩ := all (fun i => i = k) (by rintro i rfl; exact ⟨pos,le_rfl⟩)
    exact singletonLower (Or.inl h.1)
  · intro len T b
    obtain ⟨w,h⟩ := prescribe pos b len
    exact ⟨_,h⟩

/-- One or two positions always permit a path with no extra row. -/
theorem shortZero (t : Fin m → ℝ) (short : m < 3) :
    counts (NormalAt t) 0 ∧ counts (IrredAt t) 0 := by
  have h : counts (NormalAt t) 0 := by
    rw [routes]
    have a : ∀ d, stepB d 1 false 3 = true := by decide +kernel
    have e : ∀ d, stepB d 3 false 5 = true := by decide +kernel
    match m with
    | 0 => exact ⟨1,(zeroRoute ..).mpr ⟨by decide,rfl⟩⟩
    | 1 => exact ⟨1,(openRoute ..).mpr ⟨3,false,0,a _,(zeroRoute ..).mpr ⟨by decide,rfl⟩,rfl⟩⟩
    | 2 => exact ⟨1,(openRoute ..).mpr ⟨3,false,0,a _,(openRoute ..).mpr
        ⟨5,false,0,e _,(zeroRoute ..).mpr ⟨by decide,rfl⟩,rfl⟩,rfl⟩⟩
    | _+3 => omega
  have l : Least (counts (NormalAt t)) 0 := ⟨h,fun _ _ => Nat.zero_le _⟩
  exact ⟨h,(minimalCount.mp l).1⟩

theorem emptyIff (m : ℕ) :
    (∃ t : Fin m → ℝ, Realizes t (fun _ => False)) ↔ 3 ≤ m := by
  constructor
  · rintro ⟨t,h⟩
    by_contra e
    have a := (shortZero t (by omega)).1
    rw [h.1] at a
    exact a
  · intro b
    exact (universalIff m 1 le_rfl).mpr b (fun _ => False) (fun _ p => False.elim p)

end
end IntervalCertificates.Pentagons.Projection.Prescribed
