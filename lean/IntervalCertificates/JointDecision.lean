import IntervalCertificates.JointSharp
import Mathlib.Data.Fintype.Pi

namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
variable {m k : ℕ}

def member (P : Finset ℕ) (n : ℕ) : Prop := n ∈ P

def matchesSet (w : Prescribed.Word m) (z r : Bool) (P : Finset ℕ) :=
  ∀ n ∈ range (m+1) ∪ P, spectrum w z r n ↔ n ∈ P

def matchesBoth (w : Prescribed.Word m) (z : Bool) (P Q : Finset ℕ) :=
  matchesSet w z false P ∧ matchesSet w z true Q

theorem matchIff (w : Prescribed.Word m) (z r : Bool) (P : Finset ℕ) :
    matchesSet w z r P ↔ spectrum w z r = member P := by
  constructor
  · intro h
    funext n
    apply propext
    constructor
    · intro e
      have small : n ≤ m := by
        obtain ⟨p,b,_,rfl,_⟩ := e
        simpa [cost] using card_le_univ (univ.filter fun i => b i = true)
      exact (h n (mem_union_left _ (mem_range.mpr (by omega)))).mp e
    · intro e
      exact (h n (mem_union_right _ e)).mpr e
  · intro h n _
    rw [h]
    rfl

def search (k : ℕ) (P Q : Finset ℕ) : Prop :=
  (∃ m : Fin (3*k+3), 1 ≤ m.val ∧ ∃ w : Prescribed.Word m.val, matchesBoth w false P Q) ∨
  (∃ w : Prescribed.Word (3*k), matchesBoth w true P Q)

theorem searchIff (P Q : Finset ℕ) (cap : ∀ n ∈ Q, n ≤ k) :
    search k P Q ↔ ∃ m, 1 ≤ m ∧ PairAt m (member P) (member Q) := by
  rw [jointIff (Q:=member Q) (k:=k) cap]
  simp only [search,matchesBoth,matchIff,Fits]
  apply or_congr_left
  constructor
  · rintro ⟨m,h,u⟩
    exact ⟨m,h,by omega,u⟩
  · rintro ⟨m,h,l,u⟩
    exact ⟨⟨m,by omega⟩,h,u⟩

local instance decGood (w : Prescribed.Word m) (z p b) : Decidable (Good w z p b) := by
  unfold Good Path
  infer_instance

def visible (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) : Finset (Row m) :=
  univ.filter (fun i => (Sum.elim (fun i => decide (label (p i) = 1 ∨ label (p i) = 3))
    (Sum.elim (fun i => decide (label (p i) = 2 ∨ label (p i) = 3)) b) i) = true)

theorem sameRows (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) :
    visible p b = readRows p b := by
  ext (i|i|i) <;> simp [visible,readRows]

local instance decMinimal (w : Prescribed.Word m) (z p b) : Decidable (∀ q c, Good w z q c → readRows q c ⊆ readRows p b → readRows p b ⊆ readRows q c) := by
  exact decidable_of_iff
    (∀ q c, Good w z q c → visible q c ⊆ visible p b → visible p b ⊆ visible q c)
    (by simp only [sameRows])

local instance decSpec (w : Prescribed.Word m) (z r n) : Decidable (spectrum w z r n) := by
  unfold spectrum
  infer_instance

local instance decSet (w : Prescribed.Word m) (z r P) : Decidable (matchesSet w z r P) := by
  unfold matchesSet
  infer_instance

local instance decBoth (w : Prescribed.Word m) (z P Q) : Decidable (matchesBoth w z P Q) := by
  unfold matchesBoth
  infer_instance

local instance decSearch (k : ℕ) (P Q : Finset ℕ) : Decidable (search k P Q) := by
  unfold search
  infer_instance

/-- A direct finite test. The separate program merges path states
    to avoid enumerating every hidden trajectory independently. -/
def test (k : ℕ) (P Q : Finset ℕ) : Bool := decide (search k P Q)

theorem testIff (P Q : Finset ℕ) (cap : ∀ n ∈ Q, n ≤ k) :
    test k P Q = true ↔ ∃ m, 1 ≤ m ∧ PairAt m (member P) (member Q) := by
  unfold test
  exact (decide_eq_true_iff).trans (searchIff P Q cap)

end IntervalCertificates.Pentagons.Projection.Joint
