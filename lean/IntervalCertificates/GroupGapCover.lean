import IntervalCertificates.GroupGapLayout

/- A missing even-starting path edge admits a cover by m vertices
   once the edge between the two terminal labels is absent. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {m i : ℕ} {L : Edges}

def separator (m i : ℕ) :=
  (range m).image fun j => if j < i then 2*j+1 else 2*j+2

theorem compulsory_path (pos : 0 < m)
    (ok : BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) L)
    (absent : link m ∉ L) (inside : i < m) : piece 0 i ∈ L := by
  by_contra miss
  have high : L ⊆ right m := fun _ h =>
    (mem_insert.mp (ok.2.1 h)).resolve_left fun eq => absent (eq ▸ h)
  have prev (j) (hj : j < i) : 2*j+1 ∈ separator m i :=
    mem_image.mpr ⟨j,mem_range.mpr (by omega),if_pos hj⟩
  have post (j) (hj : i ≤ j) (u : j < m) : 2*j+2 ∈ separator m i :=
    mem_image.mpr ⟨j,mem_range.mpr u,if_neg (by omega)⟩
  have centre : 2*m ∈ separator m i := by
    have mem := post (m-1) (by omega) (by omega)
    rwa [show 2*(m-1)+2=2*m by omega] at mem
  have hits (e) (he : e ∈ L) : ∃ x ∈ e, x ∈ separator m i := by
    rcases mem_union.mp (high he) with a | b
    · rcases mem_insert.mp a with eq | h
      · subst e
        exact ⟨2*m,in_pair.mpr (Or.inr rfl),centre⟩
      obtain ⟨j,q,rfl⟩ := on_lane.mp h
      rcases lt_or_ge j i with z | z
      · exact ⟨_,in_piece.mpr (Or.inl rfl),prev j z⟩
      exact ⟨_,in_piece.mpr (Or.inr rfl),post j z q⟩
    rcases mem_insert.mp b with eq | h
    · subst e
      exact ⟨2*m,in_pair.mpr (Or.inl rfl),centre⟩
    obtain ⟨j,q,rfl⟩ := on_lane.mp h
    have ne : j ≠ i := fun eq => miss (eq ▸ he)
    rcases lt_or_gt_of_ne ne with z | z
    · exact ⟨_,in_piece.mpr (Or.inr rfl),prev j z⟩
    exact ⟨2*(j-1)+2,in_piece.mpr (Or.inl (by omega)),post (j-1) (by omega) (by omega)⟩
  obtain ⟨M,top⟩ := topExists L
  have b := Construction.matchingBound (C:=separator m i) (T:=∅)
    (fun e he => (simple pos _ (ok.2.1 (top.sub he))).2)
    (fun e he => Or.inr (hits e (top.sub he))) (packed top)
  have small : (separator m i).card ≤ m := card_image_le.trans (card_range m).le
  rw [top.size,card_empty] at b
  have := ok.2.2.1
  omega

theorem only_spokes {e : Finset ℕ}
    (h : e ∈ right m) {x : ℕ} (hx : x ∈ e) (tail : 2*m < x) :
    (x = 2*m+1 ∧ e = piece 0 m) ∨ (x = 2*m+2 ∧ e = spoke m) := by
  rcases mem_union.mp h with h | h
  · rcases mem_insert.mp h with rfl | h
    · have := in_pair.mp hx
      omega
    obtain ⟨i,k,rfl⟩ := on_lane.mp h
    have := in_piece.mp hx
    omega
  rcases mem_insert.mp h with rfl | h
  · have := in_pair.mp hx
    exact Or.inr ⟨by omega,rfl⟩
  obtain ⟨i,k,rfl⟩ := on_lane.mp h
  have := in_piece.mp hx
  exact Or.inl ⟨by omega,congrArg (piece 0) (by omega)⟩

theorem choice (pos : 0 < m)
    (ok : BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) L) :
    left m ⊆ L ∨ L = right m := by
  by_cases h : link m ∈ L
  · exact Or.inl (insert_subset h ok.1)
  have high : L ⊆ right m := fun _ g =>
    (mem_insert.mp (ok.2.1 g)).resolve_left fun eq => h (eq ▸ g)
  have labels (x : ℕ) (a : 2*m < x) (b : x < 2*m+3) :
      (x = 2*m+1 ∧ piece 0 m ∈ L) ∨ (x = 2*m+2 ∧ spoke m ∈ L) := by
    obtain ⟨e,he,k⟩ := mem_biUnion.mp (show x ∈ verts L by
      rw [all_labels pos ok]; exact mem_range.mpr b)
    rcases only_spokes (high he) k a with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inl ⟨v,he⟩
    exact Or.inr ⟨v,he⟩
  have p := (labels (2*m+1) (by omega) (by omega)).resolve_right (by omega)
  have q := (labels (2*m+2) (by omega) (by omega)).resolve_left (by omega)
  refine Or.inr (Subset.antisymm high (union_subset ok.1 (insert_subset q.2 ?_)))
  intro e he
  obtain ⟨i,k,rfl⟩ := on_lane.mp he
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ k) with lt | rfl
  · exact compulsory_path pos ok h lt
  exact p.2

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
