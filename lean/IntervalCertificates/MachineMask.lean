import IntervalCertificates.AutomatonReduction

/- The seven masks encode visible subsets after singleton folding.
   An entry packs two rows of four three-bit indices, one per
   observation, with the unpaid row in the low bits. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

def visibleStep (i k : Fin 7) (a : Fin 4) (b : Bool) : Fin 7 :=
  ⟨(((![![0,0,0,0,0,0,0],![1,1310721,10485761,8388609,6291457,65537,1],![11798528,10487808,10487808,8390656,6293504,6293504,6359040],![11799040,10488320,10488320,10488320,12585472,12585472,12651008],![320,1311040,10486080,10486080,12583232,12583232,12648768],![0,0,11796480,11796480,13893632,13893632,13959168],![11799360,11799360,11799360,11799360,13896512,13896512,13962048]] : Fin 7 → Fin 7 → ℕ) i k >>> ((if b then 12 else 0) + 3*a.val)) % 8) % 7, by omega⟩

def initialMask (a : Fin 4) : Fin 7 := ![1,2,5,6] a

private def packed (n : ℕ) : Fin 7 :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else
  if n = 4 then 3 else if n = 8 then 4 else if n = 28 then 6 else 5

private def standard (j : Fin 8) : ℕ := ![0,1,2,4,8,16,28,32] j

private theorem readStandard (j : Fin 8) :
    fold (fun q => bits (standard j) q = true) = decode (packed (standard j)) := by
  induction j using Fin.lastCases with
  | last =>
    have eq : (fun q => bits (standard (Fin.last 7)) q = true) = (fun q => q = 5) :=
      funext fun q => propext ((show ∀ q, bits (standard (Fin.last 7)) q = true ↔ q = 5
        by decide) q)
    rw [eq,fold,if_pos rfl]
    exact funext fun q => propext ((show ∀ q, q = 4 ↔
      bits (code (packed (standard (Fin.last 7)))) q = true by decide) q)
  | cast j =>
    have h : ∀ k : Fin 7, ∃ q, ¬ (bits (standard k.castSucc) q = true ↔ q = 5) :=
      by decide
    rw [fold,if_neg]
    · have g : ∀ k : Fin 7, standard k.castSucc = code (packed (standard k.castSucc)) :=
        by decide
      exact funext fun q => congrArg (fun n => bits n q = true) (g j)
    · intro e
      obtain ⟨q,hq⟩ := h j
      exact hq (iff_of_eq (congrFun e q))

private theorem initialCheck :
    ∀ a, ∃ j, packed (standard j) = initialMask a ∧
      ∀ q, (label q = a ↔ bits (standard j) q = true) := by decide

theorem initialCorrect (a : Fin 4) :
    fold (fun q => label q = a) = decode (initialMask a) := by
  obtain ⟨j,h,g⟩ := initialCheck a
  rw [← h,← readStandard,show (fun q => label q = a) =
      (fun q => bits (standard j) q = true) from funext fun q => propext (g q)]

private theorem joinedCheck :
    ∀ i k b q, (∃ p, bits (code i) p = true ∧ stepB k p b q = true) ↔
      bits (joined i k b) q = true := by decide

private theorem visibleCheck :
    ∀ i k a b, ∃ j, packed (standard j) = visibleStep i k a b ∧
      ∀ q, (label q = a ∧ bits (joined i k b) q = true) ↔ bits (standard j) q = true :=
  by decide

theorem visibleCorrect (i k : Fin 7) (a : Fin 4) (b : Bool) :
    fold (update (decode i) k a b) = decode (visibleStep i k a b) := by
  obtain ⟨j,h,g⟩ := visibleCheck i k a b
  rw [← h,← readStandard]
  apply congrArg fold
  funext q
  exact propext ((and_congr_right' (joinedCheck i k b q)).trans (g q))

theorem decodeInjective : Function.Injective decode := by
  have h : ∀ i j, (∀ q, bits (code i) q = bits (code j) q) → i = j := by decide
  intro i j e
  exact h i j fun q => Bool.eq_iff_iff.mpr (iff_of_eq (congrFun e q))

theorem decodeLive (i : Fin 7) : inhabited (decode i) ↔ i ≠ 0 :=
  (show ∀ i : Fin 7, (∃ q, bits (code i) q = true) ↔ i ≠ 0 by decide) i

end IntervalCertificates.Pentagons.Automaton.Machine
