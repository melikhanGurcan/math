import IntervalCertificates.GroupGapTransfer

/- If the matching has maximum size in H, each deleted edge can
   account for at most one label outside that matching. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V W : Finset ℕ} {E H X Y U M : Edges} {r t : ℕ}

theorem one_outside (sim : Simple V H) (top : Top H M) (e : Finset ℕ) (m : e ∈ H) :
    (e \ verts M).card ≤ 1 := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (sim e m).2
  subst e
  by_cases hx : x ∈ verts M
  · have sub : ({x,y} : Finset ℕ) \ verts M ⊆ {y} := by
      intro w g
      obtain ⟨h,k⟩ := mem_sdiff.mp g
      exact (mem_insert.mp h).resolve_left fun l => k (l.symm ▸ hx)
    simpa using card_le_card sub
  have hy : y ∈ verts M := by
    by_contra miss
    exact (netOf sim).independent top.sub top.size top.cov hx miss m
  have sub : ({x,y} : Finset ℕ) \ verts M ⊆ {x} := by
    intro w g
    obtain ⟨h,k⟩ := mem_sdiff.mp g
    exact mem_singleton.mpr ((mem_insert.mp h).resolve_right fun l =>
      k ((mem_singleton.mp l).symm ▸ hy))
  simpa using card_le_card sub

theorem labelLoss (sim : Simple V H) (top : Top H M) (sub : X ⊆ H) (Y : Edges) :
    (verts X).card ≤ (verts (X ∩ Y ∪ M)).card + (X \ Y).card := by
  let D := (X \ Y).biUnion fun e => e \ verts M
  have u : verts X ⊆ verts (X ∩ Y ∪ M) ∪ D := by
    intro x h
    obtain ⟨e,g,k⟩ := mem_biUnion.mp h
    by_cases inY : e ∈ Y
    · exact mem_union_left _ (mem_biUnion.mpr ⟨e,mem_union_left _ (mem_inter.mpr ⟨g,inY⟩),k⟩)
    by_cases inM : x ∈ verts M
    · exact mem_union_left _ (labelsMono subset_union_right inM)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨e,mem_sdiff.mpr ⟨g,inY⟩,mem_sdiff.mpr ⟨k,inM⟩⟩)
  have h : D.card ≤ (X \ Y).card := by
    calc
      D.card ≤ ∑ e ∈ X \ Y, (e \ verts M).card := card_biUnion_le
      _ ≤ ∑ _e ∈ X \ Y, (1 : ℕ) :=
        sum_le_sum fun e he => one_outside sim top e (sub (mem_sdiff.mp he).1)
      _ = _ := by simp
  exact (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

theorem supplement (enough : t ≤ (verts Y).card) (U : Edges) :
    ∃ B ⊆ Y, B.card ≤ t - (verts U).card ∧ t ≤ (verts (U ∪ B)).card := by
  have room : t - (verts U).card ≤ (verts Y \ verts U).card := by
    rw [card_sdiff]
    have n := card_le_card (inter_subset_left (s₁:=verts U) (s₂:=verts Y))
    omega
  obtain ⟨W,_,low,eq⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) room
  have one (x : ℕ) : ∃ e, x ∈ W → e ∈ Y ∧ x ∈ e := by
    by_cases h : x ∈ W
    · obtain ⟨e,m,j⟩ := mem_biUnion.mp (mem_sdiff.mp (low h)).1
      exact ⟨e,fun _ => ⟨m,j⟩⟩
    exact ⟨∅,fun v => (h v).elim⟩
  let g := fun x => (one x).choose
  have sub : W.image g ⊆ Y := by
    intro e he
    obtain ⟨x,h,rfl⟩ := mem_image.mp he
    exact ((one x).choose_spec h).1
  have inside : W ⊆ verts (W.image g) :=
    fun x h => mem_biUnion.mpr ⟨g x,mem_image_of_mem _ h,((one x).choose_spec h).2⟩
  have dis : Disjoint W (verts U) := disjoint_left.mpr fun _ m => (mem_sdiff.mp (low m)).2
  have le := card_le_card (union_subset_union (Subset.refl (verts U)) inside)
  rw [card_union_of_disjoint dis.symm,eq] at le
  refine ⟨W.image g,sub,card_image_le.trans eq.le,?_⟩
  rw [unionLabels]
  omega

theorem top_jump (sim : Simple V H) (top : rank H ≤ r)
    (left : BaseAdmissible E H r t X) (right : BaseAdmissible E H r t Y)
    (ess : Essential E H r t X Y) :
    Y.card ≤ X.card + r := by
  obtain ⟨M,m⟩ := topExists Y
  have q := rankMono right.2.1
  have rY : rank Y = r := le_antisymm (q.trans top) right.2.2.1
  have rH : rank H = rank Y := le_antisymm (top.trans right.2.2.1) q
  have topM : Top H M := ⟨m.sub.trans right.2.1,m.size.trans rH.symm,
    by rw [rH]; exact m.cov⟩
  let U := X ∩ Y ∪ M
  have lost : (verts X).card ≤ (verts U).card + (X \ Y).card :=
    labelLoss sim topM left.2.1 Y
  obtain ⟨B,b,small,cover⟩ := supplement right.2.2.2 U
  have sub : U ∪ B ⊆ Y := union_subset (union_subset inter_subset_right m.sub) b
  have low : E ⊆ U ∪ B := by
    exact (show E ⊆ X ∩ Y from fun _ h => mem_inter.mpr ⟨left.1 h,right.1 h⟩).trans
      (subset_union_left.trans subset_union_left)
  have matchM : M ⊆ U ∪ B := subset_union_right.trans subset_union_left
  have bound : r ≤ rank (U ∪ B) :=
    (m.size.trans rY).symm.le.trans (upper matchM (packed m))
  have keep := ess _ sub ⟨low,sub.trans right.2.1,bound,cover⟩
  have inside : Y \ X ⊆ M ∪ B := by
    intro e h
    rcases mem_union.mp (keep h) with u | v
    · exact mem_union_left _ ((mem_union.mp u).resolve_left
        fun k => (mem_sdiff.mp h).2 (mem_inter.mp k).1)
    exact mem_union_right _ v
  have size := (card_le_card inside).trans (card_union_le M B)
  have total := difference X Y
  have mc := m.size
  have inc := left.2.2.2
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
