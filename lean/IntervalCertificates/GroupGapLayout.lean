import IntervalCertificates.GroupGapOdd

/- Both end choices in the odd family attain the incidence and matching
   quotas. The ambient graph has matching number m+1. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {m s i j : ℕ} {L : Edges}

theorem placed (a : i < j) (b : j < 2*m+3) :
    pair i j ⊆ vertices m ∧ (pair i j).card = 2 := by
  refine ⟨?_,pair_size a⟩
  intro x h
  have := in_pair.mp h
  exact mem_range.mpr (by omega)

theorem simple (pos : 0 < m) : Simple (vertices m) (whole m) := by
  intro e h
  rcases mem_insert.mp h with h | h
  · subst e
    exact placed (by omega) (by omega)
  rcases mem_union.mp h with h | h
  · rcases mem_insert.mp h with h | h
    · subst e
      exact placed (by omega) (by omega)
    obtain ⟨i,b,rfl⟩ := on_lane.mp h
    exact placed (by omega) (by omega)
  rcases mem_insert.mp h with h | h
  · subst e
    exact placed (by omega) (by omega)
  obtain ⟨i,b,rfl⟩ := on_lane.mp h
  exact placed (by omega) (by omega)

theorem feasibleLane (low : fixed m ⊆ L) (high : L ⊆ whole m)
    (inc : lane s (m+1) ⊆ L)
    {v : ℕ} (add : v ∈ verts L) (more : v ∉ verts (lane s (m+1))) :
    BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) L := by
  have strict : (verts (lane s (m+1))).card < (verts L).card :=
    card_lt_card ⟨labelsMono inc, fun q => more (q add)⟩
  have pack := lane_packed s (m+1)
  have covered : (verts (lane s (m+1))).card = 2*(m+1) :=
    (show (verts (lane s (m+1))).card = 2*(lane s (m+1)).card from pack).trans
      (by rw [lane_size])
  exact ⟨low,high,(lane_size s (m+1)).symm.le.trans (upper inc pack),by omega⟩

theorem left_ok (m : ℕ) :
    BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) (left m) := by
  have inc : lane 1 (m+1) ⊆ left m := by
    intro e h
    obtain ⟨i,z,rfl⟩ := on_lane.mp h
    by_cases q : i = m
    · subst i
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_insert_of_mem (on_lane.mpr ⟨i,by omega,rfl⟩))
  have extra : 0 ∈ verts (left m) := mem_biUnion.mpr
    ⟨pin m,mem_insert_of_mem (mem_insert_self _ _),in_pair.mpr (Or.inl rfl)⟩
  refine feasibleLane (subset_insert _ _) (insert_subset (mem_insert_self _ _)
    (subset_union_left.trans (subset_insert _ _))) inc extra ?_
  intro h
  obtain ⟨e,he,b⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := on_lane.mp he
  have := in_piece.mp b
  omega

theorem right_ok (m : ℕ) :
    BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) (right m) := by
  have inc : lane 0 (m+1) ⊆ right m :=
    (subset_insert _ _).trans subset_union_right
  have extra : 2*m+2 ∈ verts (right m) := mem_biUnion.mpr
    ⟨spoke m,mem_union_right _ (mem_insert_self _ _),in_pair.mpr (Or.inr rfl)⟩
  refine feasibleLane subset_union_left (subset_insert _ _) inc extra ?_
  intro h
  obtain ⟨e,he,b⟩ := mem_biUnion.mp h
  obtain ⟨i,u,rfl⟩ := on_lane.mp he
  have := in_piece.mp b
  omega

theorem exact_rank (pos : 0 < m) : rank (whole m) = m+1 := by
  have lo := (left_ok m).2.2.1.trans (rankMono (left_ok m).2.1)
  obtain ⟨M,top⟩ := topExists (whole m)
  have hi := card_le_card (labelsInside (show Simple (vertices m) M from
    fun e h => simple pos _ (top.sub h)))
  rw [top.cov,vertices,card_range] at hi
  omega

theorem all_labels (pos : 0 < m)
    (ok : BaseAdmissible (fixed m) (whole m) (m+1) (2*m+3) L) :
    verts L = vertices m := by
  exact eq_of_subset_of_card_le ((labelsMono ok.2.1).trans (labelsInside (simple pos)))
    (by rw [vertices,card_range]; exact ok.2.2.2)

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
