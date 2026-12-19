import IntervalCertificates.PrescribedContrast

/- The two projections use the same accepted paths. An optional restriction
   requires the first pair to be absent, as it is after a silent prefix. -/
namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section
variable {m : ℕ}

def Good (w : Prescribed.Word m) (z : Bool) (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) :=
  Path w p b ∧ p (Fin.last m) ≠ 0 ∧ (z = true → p 0 = 0)

def spectrum (w : Prescribed.Word m) (z minimal : Bool) (k : ℕ) : Prop :=
  ∃ p b, Good w z p b ∧ cost b = k ∧
    (minimal = true → ∀ q c, Good w z q c → readRows q c ⊆ readRows p b →
      readRows p b ⊆ readRows q c)

def Fits (w : Prescribed.Word m) (z : Bool) (P Q : ℕ → Prop) :=
  spectrum w z false = P ∧ spectrum w z true = Q

def PairAt (m : ℕ) (P Q : ℕ → Prop) :=
  ∃ t : Fin m → ℝ, counts (NormalAt t) = P ∧ counts (IrredAt t) = Q

theorem transfer (t : Fin m → ℝ) (r : Bool) :
    spectrum (digit ∘ t) false r =
    counts (fun u => NormalAt t u ∧ (r = true → IrredAt t u)) := by
  funext n
  apply propext
  constructor
  · rintro ⟨p,b,⟨f,l,_⟩,rfl,e⟩
    obtain ⟨u,h,s⟩ := (supportPathIff (t:=t)).mpr ⟨p,b,f,l,rfl⟩
    refine ⟨u,⟨h,fun a => ⟨h,?_⟩⟩,congrArg card (bitsOfRows s)⟩
    intro v g sub
    obtain ⟨q,c,i,j,k⟩ := supportPathIff.mp ⟨v,g,rfl⟩
    rw [s,← k] at sub ⊢
    exact e a q c ⟨i,j,by simp⟩ sub
  · rintro ⟨u,⟨h,e⟩,rfl⟩
    obtain ⟨p,b,f,l,s⟩ := supportPathIff.mp ⟨u,h,rfl⟩
    refine ⟨p,b,⟨f,l,by simp⟩,congrArg card (bitsOfRows s.symm).symm,?_⟩
    rintro a q c ⟨i,j,_⟩ sub
    obtain ⟨v,g,k⟩ := (supportPathIff (t:=t)).mpr ⟨q,c,i,j,rfl⟩
    rw [s,← k] at sub ⊢
    exact (e a).2 v g sub

theorem ordinary (t : Fin m → ℝ) : spectrum (digit ∘ t) false false = counts (NormalAt t) := by
  rw [transfer]
  simp

theorem minimal (t : Fin m → ℝ) : spectrum (digit ∘ t) false true = counts (IrredAt t) := by
  rw [transfer]
  congr 1
  funext u
  exact propext ⟨fun h => h.2 rfl,fun h => ⟨h.1,fun _ => h⟩⟩

theorem finiteAt (m : ℕ) (P Q : ℕ → Prop) :
    PairAt m P Q ↔ ∃ w : Prescribed.Word m, Fits w false P Q := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨_,(ordinary t).trans h,(minimal t).trans g⟩
  · rintro ⟨w,h,g⟩
    refine ⟨slope ∘ w,?_⟩
    rw [← ordinary,← minimal,realized]
    exact ⟨h,g⟩

end
end IntervalCertificates.Pentagons.Projection.Joint
