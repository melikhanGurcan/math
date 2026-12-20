import IntervalCertificates.GroupGapRun
import IntervalCertificates.GroupCoverClique

/- An odd number of labels. Vertex 2m joins both ends of a path.
   The last two labels are joined to it and to one another. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

def pair (i j : ℕ) : Finset ℕ := {i,j}
def piece (s i : ℕ) := pair (2*i+s) (2*i+s+1)
def lane (s m : ℕ) : Edges := (range m).image (piece s)
def pin (m : ℕ) := pair 0 (2*m)
def spoke (m : ℕ) := pair (2*m) (2*m+2)
def link (m : ℕ) := pair (2*m+1) (2*m+2)
def vertices (m : ℕ) := range (2*m+3)
def fixed (m : ℕ) := insert (pin m) (lane 1 m)
def extras (m : ℕ) := insert (spoke m) (lane 0 (m+1))
def left (m : ℕ) := insert (link m) (fixed m)
def right (m : ℕ) := fixed m ∪ extras m
def whole (m : ℕ) := insert (link m) (right m)

variable {m s i j k l x : ℕ} {e : Finset ℕ}

theorem in_pair : x ∈ pair i j ↔ x = i ∨ x = j := by
  simp [pair]

theorem pair_size (h : i < j) : (pair i j).card = 2 := by
  simp [pair,h.ne]

theorem sorted_eq (h : i < j) (u : k < l) (eq : pair i j = pair k l) :
    i = k ∧ j = l := by
  have a := in_pair.mp (show i ∈ pair k l from eq ▸ in_pair.mpr (Or.inl rfl))
  have b := in_pair.mp (show j ∈ pair k l from eq ▸ in_pair.mpr (Or.inr rfl))
  omega

theorem on_lane : e ∈ lane s m ↔ ∃ i, i < m ∧ piece s i = e := by
  simp [lane]

theorem in_piece : x ∈ piece s i ↔ x = 2*i+s ∨ x = 2*i+s+1 :=
  in_pair

theorem piece_eq {b : ℕ} (h : piece s i = piece b j) :
    2*i+s = 2*j+b :=
  (sorted_eq (by omega) (by omega) (show pair (2*i+s) (2*i+s+1) =
    pair (2*j+b) (2*j+b+1) from h)).1

theorem lane_size (s m : ℕ) : (lane s m).card = m := by
  have inj : Set.InjOn (piece s) ↑(range m) := by
    intro i _ j _ h
    have := piece_eq h
    omega
  exact (card_image_of_injOn inj).trans (card_range m)

theorem lane_packed (s m : ℕ) : Packed id (lane s m) := by
  have clean : (↑(lane s m) : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := on_lane.mp ha
    obtain ⟨j,_,rfl⟩ := on_lane.mp hb
    have diff : i ≠ j := fun eq => ne (congrArg (piece s) eq)
    exact disjoint_left.mpr fun v u z => by
      have := in_piece.mp u
      have := in_piece.mp z
      omega
  have two (e) (h : e ∈ lane s m) : (id e).card = 2 := by
    obtain ⟨i,_,rfl⟩ := on_lane.mp h
    exact pair_size (by omega)
  unfold Packed
  rw [card_biUnion clean,sum_congr rfl two]
  simp [Nat.mul_comm]

theorem no_pin (m : ℕ) : pin m ∉ lane 1 m := by
  intro h
  obtain ⟨i,_,e⟩ := on_lane.mp h
  have z : 0 ∈ piece 1 i := e.symm ▸ (show 0 ∈ pin m from in_pair.mpr (Or.inl rfl))
  have := in_piece.mp z
  omega

theorem no_spoke (m : ℕ) : spoke m ∉ lane 0 (m+1) := by
  intro h
  obtain ⟨i,u,e⟩ := on_lane.mp h
  have z : 2*m+2 ∈ piece 0 i :=
    e.symm ▸ (show 2*m+2 ∈ spoke m from in_pair.mpr (Or.inr rfl))
  have := in_piece.mp z
  omega

theorem no_link (m : ℕ) : link m ∉ right m := by
  intro h
  have a : 2*m+2 ∈ link m := in_pair.mpr (Or.inr rfl)
  have b : 2*m+1 ∈ link m := in_pair.mpr (Or.inl rfl)
  rcases mem_union.mp h with f | g
  · rcases mem_insert.mp f with z | z
    · rw [z] at a
      have := in_pair.mp a
      omega
    obtain ⟨i,u,e⟩ := on_lane.mp z
    rw [← e] at a
    have := in_piece.mp a
    omega
  rcases mem_insert.mp g with z | z
  · rw [z] at b
    have := in_pair.mp b
    omega
  obtain ⟨i,u,e⟩ := on_lane.mp z
  rw [← e] at a
  have := in_piece.mp a
  omega

theorem separate (pos : 0 < m) : Disjoint (fixed m) (extras m) := by
  apply disjoint_left.mpr
  intro e a b
  rcases mem_insert.mp a with q | q
  · subst e
    rcases mem_insert.mp b with u | u
    · have := sorted_eq (by omega) (by omega)
        (show pair 0 (2*m) = pair (2*m) (2*m+2) from u)
      omega
    obtain ⟨i,_,z⟩ := on_lane.mp u
    have := sorted_eq (by omega) (by omega)
      (show pair (2*i+0) (2*i+0+1) = pair 0 (2*m) from z)
    omega
  obtain ⟨i,hi,rfl⟩ := on_lane.mp q
  rcases mem_insert.mp b with u | u
  · have := sorted_eq (by omega) (by omega)
      (show pair (2*i+1) (2*i+1+1) = pair (2*m) (2*m+2) from u)
    omega
  obtain ⟨j,_,z⟩ := on_lane.mp u
  have := piece_eq z
  omega

theorem sizes (pos : 0 < m) :
    (fixed m).card = m+1 ∧ (extras m).card = m+2 ∧ (left m).card = m+2 ∧
    (right m).card = 2*m+3 ∧ (whole m).card = 2*m+4 := by
  have no : link m ∉ fixed m := fun h => no_link m (mem_union_left _ h)
  have f : (fixed m).card = m+1 := by rw [fixed,card_insert_of_notMem (no_pin m),lane_size]
  have e : (extras m).card = m+2 := by
    rw [extras,card_insert_of_notMem (no_spoke m),lane_size]
  have r : (right m).card = 2*m+3 := by
    rw [right,card_union_of_disjoint (separate pos),f,e]
    omega
  exact ⟨f,e,by rw [left,card_insert_of_notMem no,f],r,
    by rw [whole,card_insert_of_notMem (no_link m),r]⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
