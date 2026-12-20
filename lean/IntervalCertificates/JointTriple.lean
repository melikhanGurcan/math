import IntervalCertificates.JointLengths
import IntervalCertificates.JointFiniteShort
import IntervalCertificates.JointFiniteReplace

/- Consequences for the original real-slope chain. All prefix hypotheses
   in JointGrowth are discharged. No slope or word length is fixed here. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth
variable {m n k : ℕ} {P Q : Counts}

theorem persistenceVerified (one : 1 ≤ m) (nz : ¬ P 0)
    (h : PairAt m P Q) (le : m ≤ n) : PairAt n P Q :=
  persistence bridgeVerified extensionVerified earlyVerified one nz h le

theorem stableVerified (pos : 0 < k) (le : 3*k ≤ m) (cap : ∀ c, Q c → c ≤ k) :
    PairAt m P Q ↔ ∃ w : Prescribed.Word (3*k), Fits w true P Q :=
  stableAtTriple bridgeVerified extensionVerified earlyVerified replacementVerified
    littleVerified pos le cap

theorem singleVerified (pos : 0 < k) (cap : ∀ c, Q c → c ≤ k) (nz : ¬ P 0) :
    (∃ r, 1 ≤ r ∧ PairAt r P Q) ↔ PairAt (3*k) P Q :=
  singleLength bridgeVerified extensionVerified earlyVerified replacementVerified
    littleVerified pos cap nz

/-- A zero-free attainable pair has one, and only one, initial length.
    Every length at least that large realizes the same pair. -/
theorem tailVerified (cap : ∀ c, Q c → c ≤ k) (nz : ¬ P 0) :
    (∃ r, 1 ≤ r ∧ PairAt r P Q) ↔
    ∃! a : ℕ, 3 ≤ a ∧ a ≤ 3 * max 1 k ∧ ∀ r, 1 ≤ r → (PairAt r P Q ↔ a ≤ r) := by
  classical
  constructor
  · intro h
    have top := (singleVerified (k:=max 1 k) (by omega)
      (fun c q => (cap c q).trans (le_max_right ..)) nz).mp h
    let a := Nat.find h
    have pa : 1 ≤ a ∧ PairAt a P Q := Nat.find_spec h
    have lo : 3 ≤ a := by
      have short := (zeroIff pa.1 pa.2).mpr
      by_contra e
      exact nz (short (by omega))
    have hi : a ≤ 3 * max 1 k := Nat.find_min' h ⟨by omega,top⟩
    refine ⟨a,⟨lo,hi,fun r hr => ⟨fun e => Nat.find_min' h ⟨hr,e⟩,
      fun le => persistenceVerified pa.1 nz pa.2 le⟩⟩,?_⟩
    rintro b ⟨bl,_,all⟩
    exact Nat.le_antisymm ((all a pa.1).mp pa.2)
      (Nat.find_min' h ⟨by omega,(all b (by omega)).mpr le_rfl⟩)
  · rintro ⟨a,⟨lo,_,all⟩,_⟩
    exact ⟨a,by omega,(all a (by omega)).mpr le_rfl⟩

/-- At every pair of positive lengths above a common threshold, the
    attainable targets agree under the specified minimal-count cap. -/
def stableBeyond (k r : ℕ) : Prop :=
  ∀ m n, 1 ≤ m → 1 ≤ n → r ≤ m → r ≤ n → ∀ P Q : Counts,
    (∀ c, Q c → c ≤ k) → (PairAt m P Q ↔ PairAt n P Q)

/-- The onset is exact, also at cap zero. The exceptional pair
    ({0},{0}) is attained at two and lost at three. -/
theorem onsetIff : stableBeyond k n ↔ 3 * max 1 k ≤ n := by
  constructor
  · intro h
    by_cases pos : 0 < k
    · rw [max_eq_right pos]
      by_contra small
      obtain ⟨P,Q,cap,hit,miss⟩ := cannotStartEarlier pos
      exact miss (max 1 n) (by omega)
        ((h (3*k) (max 1 n) (by omega) (by omega) (by omega) (by omega) P Q cap).mp hit)
    · by_contra small
      have two : PairAt 2 (segment 0) (segment 0) := atTwo.mpr (Or.inl ⟨rfl,rfl⟩)
      have three := (h 2 3 (by omega) (by omega) (by omega) (by omega)
        (segment 0) (segment 0) (fun c e => le_trans e (Nat.zero_le _))).mp two
      exact noZero (by decide) three (Nat.zero_le _)
  · intro low r s _ _ hr hs P Q cap
    have p : 0 < max 1 k := by omega
    have u := fun c h => (cap c h).trans (le_max_right 1 k)
    exact (stableVerified p (le_trans low hr) u).trans
      (stableVerified p (le_trans low hs) u).symm

end IntervalCertificates.Pentagons.Projection.Joint.Growth
