import IntervalCertificates.JointBridge
import IntervalCertificates.JointFiniteTests
import IntervalCertificates.JointFiniteFree

/- Zero has an exact interpretation in the pair spectrum. It forces
   one of four exceptional pairs, and no pair with zero persists. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth
open FiniteMasks
variable {P Q : Counts} {m : ℕ}

/-- An initial interval of counts, including zero. -/
def segment (r : ℕ) : Counts := fun c => c ≤ r

def rectangle (P Q : Counts) (r s : ℕ) := P = segment r ∧ Q = segment s

def exceptions (P Q : Counts) :=
  rectangle P Q 0 0 ∨ rectangle P Q 1 1 ∨ rectangle P Q 2 1 ∨ rectangle P Q 2 2

theorem rowPair {x : Mask} {r s : ℕ}
    (e : normal x = 2^(r+1)-1) (f : FiniteMasks.minimal x = 2^(s+1)-1) :
    out (decode x) P Q ↔ rectangle P Q r s := by
  unfold out rectangle segment
  simp only [← normal_iff,← minimal_iff]
  simp only [e,f,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨funext fun c => propext (l c),funext fun c => propext (h c)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem outputLayer {a : Table} (h : exactLayer false m a) :
    PairAt m P Q ↔ ∃ i : Fin a.n, out (decode (a.row i.val)) P Q := by
  rw [← realIff bridgeVerified]
  constructor
  · rintro ⟨x,g,u⟩
    obtain ⟨i,e,rfl⟩ := (h _).mp g
    exact ⟨⟨i,e⟩,u⟩
  · rintro ⟨i,u⟩
    exact ⟨_,(h _).mpr ⟨i.val,i.isLt,rfl⟩,u⟩

theorem atOne : PairAt 1 P Q ↔ rectangle P Q 1 1 := by
  have check : ∀ i : Fin a1.n, normal (a1.row i.val) = 3 ∧ FiniteMasks.minimal (a1.row i.val) = 3 :=
    by decide +kernel
  rw [outputLayer a1_exact]
  constructor
  · rintro ⟨i,g⟩
    exact (rowPair (r:=1) (s:=1) (check i).1 (check i).2).mp g
  · intro h
    exact ⟨⟨0,by decide⟩,(rowPair (r:=1) (s:=1) (check ⟨0,by decide⟩).1 (check ⟨0,by decide⟩).2).mpr h⟩

theorem atTwo : PairAt 2 P Q ↔ exceptions P Q := by
  have check : ∀ i : Fin a2.n, (normal (a2.row i.val) = 1 ∧ FiniteMasks.minimal (a2.row i.val) = 1) ∨
      (normal (a2.row i.val) = 3 ∧ FiniteMasks.minimal (a2.row i.val) = 3) ∨
      (normal (a2.row i.val) = 7 ∧ FiniteMasks.minimal (a2.row i.val) = 3) ∨
      (normal (a2.row i.val) = 7 ∧ FiniteMasks.minimal (a2.row i.val) = 7) := by decide +kernel
  rw [outputLayer a2_exact]
  constructor
  · rintro ⟨i,g⟩
    rcases check i with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact Or.inl ((rowPair (r:=0) (s:=0) e f).mp g)
    · exact Or.inr (Or.inl ((rowPair (r:=1) (s:=1) e f).mp g))
    · exact Or.inr (Or.inr (Or.inl ((rowPair (r:=2) (s:=1) e f).mp g)))
    · exact Or.inr (Or.inr (Or.inr ((rowPair (r:=2) (s:=2) e f).mp g)))
  · rintro (h|h|h|h)
    · exact ⟨⟨0,by decide⟩,(rowPair (x:=a2.row 0) (r:=0) (s:=0) (by decide) (by decide)).mpr h⟩
    · exact ⟨⟨1,by decide⟩,(rowPair (x:=a2.row 1) (r:=1) (s:=1) (by decide) (by decide)).mpr h⟩
    · exact ⟨⟨7,by decide⟩,(rowPair (x:=a2.row 7) (r:=2) (s:=1) (by decide) (by decide)).mpr h⟩
    · exact ⟨⟨2,by decide⟩,(rowPair (x:=a2.row 2) (r:=2) (s:=2) (by decide) (by decide)).mpr h⟩

theorem zeroIff (pos : 0 < m) (h : PairAt m P Q) : P 0 ↔ m ≤ 2 := by
  constructor
  · intro hp
    by_contra e
    exact noZero (by omega) h hp
  · intro hi
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · rw [(atOne.mp h).1]
      exact Nat.zero_le _
    rcases atTwo.mp h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> exact Nat.zero_le _

theorem zeroTargets (hz : P 0) : (∃ r, 1 ≤ r ∧ PairAt r P Q) ↔ exceptions P Q := by
  constructor
  · rintro ⟨r,pos,h⟩
    have small := (zeroIff pos h).mp hz
    rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
    · exact Or.inr (Or.inl (atOne.mp h))
    exact atTwo.mp h
  · intro e
    exact ⟨2,by decide,atTwo.mpr e⟩

end IntervalCertificates.Pentagons.Projection.Joint.Growth
