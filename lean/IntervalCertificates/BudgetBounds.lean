import IntervalCertificates.PartialCoverage

namespace IntervalCertificates.Acoustic.Budget
open Finset

/-- Formula (2), at a single group. The lower endpoint accounts for
    the labels that cannot be reached with full pairs in this group. -/
def Admitted (N M D F m v ν q : ℕ) : Prop :=
  let B := N - F
  let h := B - v
  let b := B - h
  h ≤ D ∧ h + max ((b+1)/2) (b-ν) ≤ q ∧ q ≤ min M (m+D)

/-- Necessary inequalities for a decomposition into paired and
    unpaired sites. Each unpaired site can add at most one label. -/
theorem fromSplit {N M D F m v ν q r h : ℕ} (small : q ≤ M)
    (count : q = r + h) (full : r ≤ m) (loss : h ≤ D)
    (a : N - F ≤ v + h) (b : N - F ≤ 2*r + h)
    (c : N - F ≤ r + ν + h) : Admitted N M D F m v ν q := by
  unfold Admitted
  dsimp
  omega

/-- Allocate as many pairs as possible after reserving compulsory
    singletons. The nontrivial last case uses all m edges. -/
theorem toSplit {N M D F m v ν q : ℕ} (a : Admitted N M D F m v ν q)
    (two : v ≤ 2*m) (one : v ≤ m + ν) :
    ∃ r h : ℕ, q = r + h ∧ q ≤ M ∧ r ≤ m ∧ h ≤ D ∧
      N - F ≤ v + h ∧ N - F ≤ 2*r + h ∧ N - F ≤ r + ν + h := by
  unfold Admitted at a
  dsimp at a
  let r := min m (q - (N - F - v))
  exact ⟨r,q-r,by unfold r; omega⟩

variable {I L : Type} [DecidableEq I] [DecidableEq L]

def MaximalPairs (f : I → Finset L) (A T : Finset I) : Prop :=
  T ⊆ A ∧ Packed f T ∧ ∀ U ⊆ A, Packed f U → U.card ≤ T.card

omit [DecidableEq I] in
/-- Existence of a maximum cardinality packing, including empty A. -/
theorem maxPairs (f : I → Finset L) (A : Finset I) : ∃ T, MaximalPairs f A T := by
  classical
  let Q := A.powerset.filter (Packed f)
  have hn : Q.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [Packed]⟩⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image Q card hn
  obtain ⟨s,h⟩ := mem_filter.mp hT
  exact ⟨T,mem_powerset.mp s,h,fun U hu hp =>
    hmax U (mem_filter.mpr ⟨mem_powerset.mpr hu,hp⟩)⟩

theorem realizePairs (f : I → Finset L) (A T : Finset I) (mx : MaximalPairs f A T)
    (small : ∀ i ∈ A, (f i).card ≤ 2) {N M D F q : ℕ}
    (a : Admitted N M D F A.card (A.biUnion f).card T.card q) :
    ∃ P ⊆ A, ∃ h : ℕ, q = P.card + h ∧ q ≤ M ∧ h ≤ D ∧
      N - F ≤ (P.biUnion f).card + h := by
  have e := exactPartial f A T mx.1 mx.2.1 mx.2.2 small
  have b := (e _ A.card).mp
    (show ∃ S ⊆ A, S.card = A.card ∧ (A.biUnion f).card ≤ (S.biUnion f).card
      from ⟨A,Subset.rfl,rfl,le_rfl⟩)
  obtain ⟨r,h,c,l,h₁,h₂,h₃,h₄,h₅⟩ := toSplit a b.2.2.1 b.2.2.2
  obtain ⟨P,hP,hc,he⟩ := (e (N-F-h) r).mpr (by omega)
  exact ⟨P,hP,h,by omega,l,h₂,by omega⟩

end IntervalCertificates.Acoustic.Budget
