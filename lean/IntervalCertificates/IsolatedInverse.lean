import IntervalCertificates.IsolatedCross
import IntervalCertificates.IsolatedSharp

namespace IntervalCertificates.Acoustic.Isolated
open Finset Budget

/-- A prescribed sequence of disjoint runs. Endpoints are recorded
    after subtracting the common loss allowance D. -/
structure Target (t r : ℕ) (k m : ℕ → ℕ) : Prop where
  nonempty : 0 < r
  lo : ∀ i < r, t ≤ 2*k i
  ordered : ∀ i < r, k i ≤ m i
  hi : ∀ i < r, m i < t
  gaps : ∀ i j, i < j → j < r → m i + 2 ≤ k j

def Desired (r D : ℕ) (k m : ℕ → ℕ) (q : ℕ) :=
  ∃ i < r, D + k i ≤ q ∧ q ≤ D + m i

variable {k m : ℕ → ℕ} {t r D n N M F : ℕ}

theorem endsDesired (d : Target t r k m) (D : ℕ) :
    Ends (Desired r D k m) r (fun i => D+m i) := by
  constructor
  · intro i hi
    refine ⟨⟨i,hi,Nat.add_le_add_left (d.ordered i hi) D,le_rfl⟩,?_⟩
    rintro ⟨j,hj,lo,up⟩
    dsimp only at lo up
    rcases lt_trichotomy i j with h|h|h
    · have := d.gaps _ _ h hj
      omega
    · subst j
      omega
    have := d.gaps _ _ h hi
    have := d.ordered i hi
    omega
  · intro i j h hj
    have := d.gaps i j h hj
    have := d.ordered j hj
    dsimp
    omega

theorem payEnds (d : Target (N-F-D) r k m)
    (feasible : Realizes n N M D F (Desired r D k m)) :
    (∀ i < r, D + m i ≤ M) ∧ (∑ i ∈ range r, m i) ≤ M := by
  classical
  obtain ⟨g,a,_,_,total,eq⟩ := feasible
  have e := endsDesired d D
  rw [← show Counts g N M D F a = Desired r D k m from
    funext fun q => propext (eq q)] at e
  have existsIndex (i : ℕ) : ∃ j, i < r → j < g ∧ D+m i = min M ((a j).m+D) := by
    by_cases hi : i < r
    · obtain ⟨j,hj,_,h⟩ := endForm e hi
      exact ⟨j,fun _ => ⟨hj,h⟩⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose j hj using existsIndex
  have sub : (range r).image j ⊆ range g := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hj i (mem_range.mp hi)).1
  have inj : Set.InjOn j ↑(range r) := by
    intro i hi l hl he
    have p := mem_range.mp hi
    have q := mem_range.mp hl
    have eq' := (hj i p).2
    rw [he,← (hj l q).2] at eq'
    rcases lt_trichotomy i l with h|h|h
    · exact False.elim ((e.2 i l h q).ne eq')
    · exact h
    exact False.elim ((e.2 l i h p).ne eq'.symm)
  refine ⟨fun i hi => (hj i hi).2.trans_le (min_le_left ..),?_⟩
  calc
    _ ≤ ∑ i ∈ range r, (a (j i)).m := by
      apply sum_le_sum
      intro i hi
      have := (hj i (mem_range.mp hi)).2
      omega
    _ = ∑ x ∈ (range r).image j, (a x).m := (sum_image (f := fun x => (a x).m) inj).symm
    _ ≤ ∑ x ∈ range g, (a x).m := sum_le_sum_of_subset sub
    _ = M := total

theorem intervalFits {u w q : ℕ} (lo : N-F-D ≤ 2*u) (mid : u ≤ w)
    (hi : w < N-F-D) (cap : D+w ≤ M) :
    Fits N M D F ⟨w,N-F-D,N-F-D-u⟩ q ↔ D+u ≤ q ∧ q ≤ D+w := by
  unfold Fits Admitted
  dsimp
  omega

/-- Exact inverse design on the central block. The number of sites
    is fixed, and additional single-edge groups are permitted. -/
theorem inverseIff (hn : N-F-D ≤ n) (pos : 3 ≤ N-F-D)
    (d : Target (N-F-D) r k m) :
    Realizes n N M D F (Desired r D k m) ↔
      (∀ i < r, D + m i ≤ M) ∧ (∑ i ∈ range r, m i) ≤ M := by
  refine ⟨payEnds d,?_⟩
  rintro ⟨cap,total⟩
  let used := ∑ i ∈ range r, m i
  let a := fun (i : ℕ) => if i < r then
    Group.mk (m i) (N-F-D) (N-F-D-k i) else Group.mk 1 2 1
  have room : used ≤ M := total
  have non := d.nonempty
  refine ⟨r + (M-used),a,by omega,?_,?_,?_⟩
  · intro i _
    unfold a
    by_cases h : i < r
    · rw [if_pos h]
      exact crossGraph hn (d.hi i h) (d.ordered i h) (d.lo i h)
    rw [if_neg h]
    exact forest (t := 2) (k := 1) (by omega) (by omega) (by omega)
  · rw [sum_range_add]
    have eq : (∑ i ∈ range r, (a i).m) = used := by
      apply sum_congr rfl
      intro i hi
      simp only [a,if_pos (mem_range.mp hi)]
    have free : (∑ i ∈ range (M-used), (a (r+i)).m) = M-used := by
      simp [a]
    omega
  · intro q
    constructor
    · rintro ⟨i,_,h⟩
      by_cases hi : i < r
      · simp only [a,if_pos hi] at h
        exact ⟨i,hi,(intervalFits (d.lo i hi) (d.ordered i hi) (d.hi i hi) (cap i hi)).mp h⟩
      simp only [a,if_neg hi,Fits,Admitted] at h
      omega
    · rintro ⟨i,hi,eq⟩
      refine ⟨i,by omega,?_⟩
      simp only [a,if_pos hi]
      exact (intervalFits (d.lo i hi) (d.ordered i hi) (d.hi i hi) (cap i hi)).mpr eq

end IntervalCertificates.Acoustic.Isolated
