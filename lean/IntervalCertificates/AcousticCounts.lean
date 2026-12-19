import IntervalCertificates.AcousticCover

namespace IntervalCertificates.Acoustic
noncomputable section
open Finset
variable {I B Z : Type} {F : Z → I → Finset (Finset B)}

/-- Each index uses a single common setting for every participating site. -/
def Possible (F : Z → I → Finset (Finset B)) (k : ℕ) := ∃ z, HasCount (F z) k

/-- Positive evidence from checked cases, and an envelope for what is left. -/
def Known (F : Z → I → Finset (Finset B)) (done : Z → Prop) (k : ℕ) :=
  ∃ z, done z ∧ HasCount (F z) k

def OpenBound (F : Z → I → Finset (Finset B)) (done : Z → Prop)
    (bound : Z → ℕ → Prop) (k : ℕ) :=
  Known F done k ∨ ∃ z, ¬done z ∧ bound z k

theorem interrupted (done : Z → Prop) (bound : Z → ℕ → Prop)
    (sound : ∀ z k, HasCount (F z) k → bound z k) (k : ℕ) :
    (Known F done k → Possible F k) ∧ (Possible F k → OpenBound F done bound k) := by
  constructor
  · rintro ⟨z,_,e⟩
    exact ⟨z,e⟩
  · rintro ⟨z,h⟩
    by_cases a : done z
    · exact Or.inl ⟨z,a,h⟩
    · exact Or.inr ⟨z,a,sound _ _ h⟩

theorem earlyClosure (done : Z → Prop) (bound : Z → ℕ → Prop)
    (sound : ∀ z k, HasCount (F z) k → bound z k)
    (closed : ∀ k, OpenBound F done bound k → Known F done k) :
    Known F done = Possible F := by
  funext k
  obtain ⟨a,b⟩ := interrupted done bound sound k
  exact propext ⟨a,fun h => closed _ (b h)⟩

variable [Fintype I] [DecidableEq I]

theorem unionIntervals (F : Z → I → Finset (Finset B)) (k : ℕ) :
    Possible F k ↔ ∃ z r, HasCount (F z) r ∧ r ≤ k ∧ k ≤ (usable (F z)).card := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨r,e⟩ := interval (show ∃ r, HasCount (F z) r from ⟨_,h⟩)
    have a := (e k).mp h
    exact ⟨z,r,(e r).mpr ⟨le_rfl,a.1.trans a.2⟩,a⟩
  · rintro ⟨z,_,h,a,b⟩
    exact ⟨z,interpolate h a b⟩

def Start (F : Z → I → Finset (Finset B)) (k : ℕ) : Prop :=
  Possible F k ∧ ¬Possible F (k-1)

variable [Fintype B] [DecidableEq B]

/-- With two distinct labels per footprint, each connected component
    begins between the matching lower bound and n-1. -/
theorem startRange (pos : 0 < Fintype.card B)
    (pairs : ∀ z i, ∀ t ∈ F z i, t.card = 2) {k : ℕ} (h : Start F k) :
    Fintype.card B ≤ 2*k ∧ k < Fintype.card B := by
  obtain ⟨⟨z,h⟩,no⟩ := h
  have a := capacity (d := 2) (fun i t h => (pairs z i t h).le) h
  obtain ⟨n,e,b⟩ := reduceCover pos (fun i t h => (pairs z i t h).ge) h
  obtain ⟨s,c,rfl⟩ := h
  have u := card_le_card (allowed c)
  refine ⟨by omega,?_⟩
  by_contra r
  exact no ⟨z,interpolate e (by omega) (by omega)⟩

/-- An increasing list of r+1 distinct component starts requires at
    least 4r+2 peaks. No finiteness of the scenario index is needed. -/
theorem separation (pos : 0 < Fintype.card B)
    (pairs : ∀ z i, ∀ t ∈ F z i, t.card = 2) (r : ℕ) (f : ℕ → ℕ)
    (beginning : ∀ i ≤ r, Start F (f i))
    (ordered : ∀ i < r, f i < f (i+1)) :
    4*r + 2 ≤ Fintype.card B := by
  have span : ∀ i ≤ r, f 0 + 2*i ≤ f i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro e
      have h := ordered i e
      have t := ih (by omega)
      have ne : f i ≠ f (i+1) - 1 := by
        intro eq
        exact (beginning _ e).2 (eq ▸ (beginning i (by omega)).1)
      omega
  have l := (startRange pos pairs (beginning 0 (by omega))).1
  have u := (startRange pos pairs (beginning r le_rfl)).2
  have := span r le_rfl
  omega

end
end IntervalCertificates.Acoustic
