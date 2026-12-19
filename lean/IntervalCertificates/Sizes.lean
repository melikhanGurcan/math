import IntervalCertificates.Linear
namespace IntervalCertificates.Room
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem massSix : rowMass (combo (1/17) 0) = 6 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => combo (1/17) 0 i ≠ 0) = ({0,7,12,15,19,20} : Finset (Fin 26)) := by
    ext i; fin_cases i <;> norm_num [combo,place] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem massFive : rowMass (combo 0 (1/34)) = 5 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => combo 0 (1/34) i ≠ 0) = ({12,15,19,20,24} : Finset (Fin 26)) := by
    ext i; fin_cases i <;> norm_num [combo,place] <;> decide
  unfold rowMass
  rw [hs]
  decide

theorem massSeven (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    rowMass (combo a g) = 7 := by
  have hs : Finset.univ.filter (fun i : Fin 26 => combo a g i ≠ 0) = ({0,7,12,15,19,20,24} : Finset (Fin 26)) := by
    ext i; fin_cases i <;> simp +decide [combo,place] <;> linarith
  unfold rowMass
  rw [hs]
  decide
end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.massFive
#print axioms IntervalCertificates.Room.massSix
#print axioms IntervalCertificates.Room.massSeven
