import IntervalCertificates.Pentagons

/- Enumerate the specified pairs and triples as sets of row sets. Each shared
   vertical pair has a single index, independently of which block contains it. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ}

private abbrev PairIndex (m : ℕ) := Fin (m+1) ⊕ Fin m ⊕ Fin m ⊕ Fin m

private def pairSet : PairIndex m → Finset (Row m)
  | .inl i => {A i, B i}
  | .inr (.inl i) => {B i.castSucc, A i.succ}
  | .inr (.inr (.inl i)) => {A i.castSucc, E i}
  | .inr (.inr (.inr i)) => {B i.succ, E i}

private theorem pairMembership {a b c d : Row m}
    (h : ({a,b} : Finset (Row m)) = {c,d}) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  have x : a ∈ ({a,b} : Finset (Row m)) := by simp
  have y : b ∈ ({a,b} : Finset (Row m)) := by simp
  rw [h] at x y
  simpa using And.intro x y

private theorem pairSetInj : Function.Injective (pairSet (m := m)) := by
  intro i j h
  rcases i with i|i|i|i <;> rcases j with j|j|j|j <;>
    have facts := pairMembership h <;> simp [A,B,E,Fin.ext_iff] at facts ⊢ <;> omega

private theorem pairSetSize (i : PairIndex m) : (pairSet i).card = 2 := by
  rcases i with i|i|i|i <;> simp [pairSet,A,B,E]

private theorem pairSetCut (i : PairIndex m) : Cut m (pairSet i) := by
  rcases i with i|i|i|i
  · exact Cut.vertical i
  · exact Cut.across i
  · exact Cut.near i
  · exact Cut.far i

private def consecutive (i : Fin (m-2)) : Finset (Row m) :=
  {E ⟨i.val,by omega⟩, E ⟨i.val+1,by omega⟩, E ⟨i.val+2,by omega⟩}

private theorem startLE {i j : Fin (m-2)} (h : consecutive i = consecutive j) :
    j.val ≤ i.val := by
  have hi : E (m := m) ⟨i.val,by omega⟩ ∈ consecutive i :=
    mem_insert_self _ _
  rw [h] at hi
  simp [consecutive,E,Fin.ext_iff] at hi
  omega

private theorem consecutiveInj : Function.Injective (consecutive (m := m)) := by
  intro i j h
  exact Fin.ext (Nat.le_antisymm (startLE h.symm) (startLE h))

private theorem consecutiveCut (i : Fin (m-2)) : Cut m (consecutive i) :=
  Cut.triple ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ ⟨i.val+2,by omega⟩ rfl rfl

private theorem tripleEq (i j k : Fin m) (h : i.val+1 = j.val)
    (g : j.val+1 = k.val) :
    ∃ t : Fin (m-2), consecutive t = {E i,E j,E k} := by
  refine ⟨⟨i.val,by omega⟩,?_⟩
  unfold consecutive
  have hj : (⟨i.val+1,by omega⟩ : Fin m) = j := Fin.ext h
  have hk : (⟨i.val+2,by omega⟩ : Fin m) = k := Fin.ext (by change i.val+2 = k.val; omega)
  simp only [hj,hk]

private theorem tripleSize (i j k : Fin m) (h : i.val+1 = j.val)
    (g : j.val+1 = k.val) : ({E i,E j,E k} : Finset (Row m)).card = 3 := by
  have h1 : i ≠ j := by omega
  have h2 : i ≠ k := by omega
  have h3 : j ≠ k := by omega
  simp [E,h1,h2,h3]

private theorem consecutiveSize (i : Fin (m-2)) : (consecutive i).card = 3 :=
  tripleSize ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ ⟨i.val+2,by omega⟩ rfl rfl

/-- All unordered two-row cuts. -/
def pairCuts (m : ℕ) : Finset (Finset (Row m)) := univ.image pairSet

/-- All three-row cuts, indexed by the start of the consecutive run. -/
def tripleCuts (m : ℕ) : Finset (Finset (Row m)) := univ.image consecutive

theorem memPairCuts (D : Finset (Row m)) :
    D ∈ pairCuts m ↔ Cut m D ∧ D.card = 2 := by
  simp only [pairCuts,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨pairSetCut i, pairSetSize i⟩
  · rintro ⟨h,d⟩
    cases h with
    | vertical i => exact ⟨.inl i,rfl⟩
    | across i => exact ⟨.inr (.inl i),rfl⟩
    | near i => exact ⟨.inr (.inr (.inl i)),rfl⟩
    | far i => exact ⟨.inr (.inr (.inr i)),rfl⟩
    | triple i j k h g => rw [tripleSize i j k h g] at d; contradiction

theorem memTripleCuts (D : Finset (Row m)) :
    D ∈ tripleCuts m ↔ Cut m D ∧ D.card = 3 := by
  simp only [tripleCuts,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨consecutiveCut i,consecutiveSize i⟩
  · rintro ⟨h,d⟩
    cases h with
    | triple i j k h g => exact tripleEq i j k h g
    | _ => simp [A,B,E] at d

theorem cutPartition (D : Finset (Row m)) :
    Cut m D ↔ D ∈ pairCuts m ∨ D ∈ tripleCuts m := by
  rw [memPairCuts,memTripleCuts]
  constructor
  · intro h
    have sz : D.card = 2 ∨ D.card = 3 := by
      cases h with
      | triple i j k e g => exact Or.inr (tripleSize i j k e g)
      | _ => left; simp [A,B,E]
    exact sz.imp (And.intro h) (And.intro h)
  · exact fun h => h.elim And.left And.left

/-- Natural subtraction gives no triple at lengths zero, one or two. -/
theorem cutCounts (m : ℕ) :
    (pairCuts m).card = 4*m + 1 ∧ (tripleCuts m).card = m-2 := by
  constructor
  · rw [pairCuts,card_image_of_injective _ pairSetInj,card_univ]
    simp [PairIndex]
    omega
  · rw [tripleCuts,card_image_of_injective _ consecutiveInj,card_univ,Fintype.card_fin]

end
end IntervalCertificates.Pentagons
