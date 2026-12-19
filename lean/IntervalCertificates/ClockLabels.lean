import IntervalCertificates.ClockSystem

/- Count the actual edge labels. The redundant marker for the removed
row is erased and the two edges of each branch are separately recorded. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

abbrev Physical (n : ℕ) := Labels × Finset (Fin n) × Finset (Fin n)

def retained (L : Labels) : Labels := (L.1.erase 23,L.2)

def expandCode (P : Code n) : Physical n := (retained P.1,P.2,P.2)

def restore (T : Physical n) : Code n :=
  ((if T.2.1 = ∅ then T.1.1 else insert 23 T.1.1,T.1.2),T.2.1)

def supports (w : Fin n → ℝ) (r d a b l h : ℝ) : Finset (Physical n) :=
  univ.filter fun T => ∃ u p q x y, expandedAttains r d a b l h w u p q x y ∧
    (retained (support u p q),used x,used y) = T

theorem restoreCode {P : Code n} (t : 23 ∈ P.1.1 ↔ P.2 ≠ ∅) :
    restore (expandCode P) = P := by
  by_cases h : P.2 = ∅
  · have z : 23 ∉ P.1.1 := fun i => t.mp i h
    simp only [restore,expandCode,retained,if_pos h,erase_eq_of_notMem z]
  · simp only [restore,expandCode,retained,if_neg h,insert_erase (t.mpr h)]

theorem physicalImage (w : Fin n → ℝ) :
    supports w r d a b l h = (lifted n r d a b l h).image expandCode := by
  ext T
  simp only [supports,lifted,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨u,p,q,x,y,e,rfl⟩
    obtain ⟨g,f⟩ := (compress w).mp e
    exact ⟨(support u p q,used x),⟨u,p,q,x,y,g,f,rfl,rfl⟩,
      by rw [← funext f.balance]; rfl⟩
  · rintro ⟨P,w',rfl⟩
    obtain ⟨u,p,q,x,y,g,f,e,z⟩ := w'
    refine ⟨u,p,q,x,y,(compress w).mpr ⟨g,f⟩,?_⟩
    rw [← funext f.balance,e,z]
    rfl

theorem noOvercount (F : Finset (Code n)) (m : ∀ P ∈ F, 23 ∈ P.1.1 ↔ P.2 ≠ ∅) :
    (F.image expandCode).card = F.card := by
  refine card_image_of_injOn ?_
  intro P hP T hT e
  exact (restoreCode (P:=P) (m P hP)).symm.trans
    ((congrArg restore e).trans (restoreCode (P:=T) (m T hT)))

theorem physicalCard (w : Fin n → ℝ) :
    (supports w r d a b l h).card = (lifted n r d a b l h).card := by
  rw [physicalImage]
  apply noOvercount
  intro P
  rw [liftedIff]
  exact And.right

theorem physicalCount (w : Fin n → ℝ) (hd : Domain r d a b l h) :
    (supports w r d a b l h).card =
      (2 ^ exponent n (active r d h) - 1) * 2 ^ (free r d a b l h).card :=
  (physicalCard w).trans (count n hd)

theorem physicalSpectrum (w : Fin n → ℝ) (k : ℕ) :
    (∃ r d a b l h, Domain r d a b l h ∧ (supports w r d a b l h).card = k) ↔
      k ∈ (profiles n).image value := by
  simp only [physicalCard]
  exact spectrum n k

theorem diamondSpectrum (w : Fin 2 → ℝ) (k : ℕ) :
    (∃ r d a b l h, Domain r d a b l h ∧ (supports w r d a b l h).card = k) ↔
      k ∈ ({1,2,3,4,6,7,8,12,14,15,16,24,28,30,48,56,60,112,120} : Finset ℕ) := by
  simp only [physicalCard]
  exact twoSpectrum k

end
end IntervalCertificates.Axis.DelayBox.Count.Clock
