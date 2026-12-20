import IntervalCertificates.GroupBergeClass
import IntervalCertificates.GroupCutFrontier

/- Barrier existence for the actual edge representation used by the
   partition recurrence. Delete a compulsory vertex into the separator,
   or peel off a sealed class charged at half its size, rounded down. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut
noncomputable section
open scoped Classical

variable {V R B : Finset ℕ} {E H P Z : Edges} {x N D F q j m b : ℕ}

theorem restrictSim (sim : Simple V H) (R : Finset ℕ) : Simple R (inside H R) :=
  fun _ he => ⟨(mem_filter.mp he).2,(sim _ (mem_filter.mp he).1).2⟩

theorem lift (r : R ⊆ B) (v : Valid (inside H B) R P) : Valid H R P :=
  ⟨v.blocks,v.covers,v.unique,fun e h s => v.keeps e (mem_filter.mpr ⟨h,s.trans r⟩) s⟩

theorem rankMono (s : E ⊆ H) : rank E ≤ rank H := by
  obtain ⟨T,a⟩ := topExists E
  exact a.size ▸ upper (a.sub.trans s) (packed a)

theorem drop (no : ¬ Exposable H x) (V : Finset ℕ) : rank (inside H (V.erase x)) < rank H := by
  obtain ⟨T,t⟩ := topExists (inside H (V.erase x))
  have s : T ⊆ H := t.sub.trans (filter_subset _ _)
  have q := upper s (packed t)
  have ex : x ∉ verts T := by
    intro h
    obtain ⟨e,m,r⟩ := mem_biUnion.mp h
    exact (mem_erase.mp ((mem_filter.mp (t.sub m)).2 r)).1 rfl
  by_contra bad
  have g := t.size
  have eq : rank (inside H (V.erase x)) = rank H := by omega
  exact no ⟨T,⟨s,g.trans eq,by rw [t.cov,eq]⟩,ex⟩

theorem addSeparator (no : ¬ Exposable H x) (hx : x ∈ V)
    (ih : Barrier (V.erase x) (inside H (V.erase x))) : Barrier V H := by
  obtain ⟨R,r,P,v,c⟩ := ih
  have s := r.trans (erase_subset x V)
  refine ⟨R,s,P,lift r v,?_⟩
  change _ ≤ rank _ at c ⊢
  rw [card_sdiff_of_subset r,card_erase_of_mem hx] at c
  rw [card_sdiff_of_subset s]
  have w := drop no V
  omega

theorem addClass (sim : Simple V H) (free : ∀ u ∈ V, Exposable H u) (hx : x ∈ V)
    (ih : Barrier (V \ cluster V H x) (inside H (V \ cluster V H x))) :
    Barrier V H := by
  let C := cluster V H x
  let B := V \ C
  have sub : C ⊆ V := filter_subset _ _
  have b : B ⊆ V := sdiff_subset
  change Barrier B (inside H B) at ih
  obtain ⟨R,r,P,v,c⟩ := ih
  have s : R ∪ C ⊆ V := union_subset (r.trans b) sub
  have D : Disjoint R C := disjoint_left.mpr fun _ h => (mem_sdiff.mp (r h)).2
  have eq : (R ∪ C) \ C = R := by
    ext y
    constructor
    · intro z
      obtain ⟨e,n⟩ := mem_sdiff.mp z
      exact (mem_union.mp e).resolve_right n
    · exact fun h => mem_sdiff.mpr ⟨mem_union_left _ h,disjoint_left.mp D h⟩
  have cut : Split H (R ∪ C) x C := by
    refine ⟨including H hx,subset_union_right,?_⟩
    intro e he u
    exact (peelClass sim free x e he).imp id fun h => fun _ m =>
      mem_sdiff.mpr ⟨u m,(mem_sdiff.mp (h m)).2⟩
  obtain ⟨fresh,y⟩ := joinBlock cut (P:=P) (by rw [eq]; exact lift r v)
  refine ⟨R ∪ C,s,insert C P,y,?_⟩
  obtain ⟨T,a,mx⟩ := free _ hx
  have near := nearPerfect sim free hx a mx
  have plus := combine sim a C
  change C.card / 2 ≤ (inside T C).card at near
  change _ + rank (inside H B) ≤ rank H at plus
  change (B \ R).card + cost P ≤ rank (inside H B) at c
  change _ ≤ rank H
  rw [card_sdiff_of_subset r] at c
  rw [card_sdiff_of_subset s,card_union_of_disjoint D,cost,sum_insert fresh]
  unfold cost at c
  have sz : B.card = V.card - C.card := card_sdiff_of_subset sub
  have rsize := card_le_card r
  have bound := card_le_card sub
  omega

theorem barrier (sim : Simple V H) : Barrier V H := by
  suffices ∀ k : ℕ, ∀ W : Finset ℕ, ∀ G : Edges, W.card ≤ k → Simple W G → Barrier W G from
    this V.card V H le_rfl sim
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W G size simple
    rcases W.eq_empty_or_nonempty with empty | ⟨x,hx⟩
    · subst W
      exact ⟨∅,empty_subset _,∅,emptyValid (nonemptyEdges simple),by simp [cost]⟩
    by_cases free : ∀ u ∈ W, Exposable G u
    · have lt : (W \ cluster W G x).card < W.card :=
        card_lt_card ⟨sdiff_subset,fun iw => (mem_sdiff.mp (iw hx)).2 (including G hx)⟩
      exact addClass simple free hx
        (ih _ (lt_of_lt_of_le lt size) _ _ le_rfl (restrictSim simple _))
    · simp only [not_forall] at free
      obtain ⟨u,hu,d⟩ := free
      have lt := card_lt_card (erase_ssubset hu)
      exact addSeparator d hu
        (ih _ (lt_of_lt_of_le lt size) _ _ le_rfl (restrictSim simple _))

theorem barriers (sim : Simple V Z) (E : Edges) : Barriers V E Z :=
  fun _ _ hi => barrier fun e h => sim e (hi h)

theorem attained (sim : Simple V H) :
    ∃ T R P, Top H T ∧ R ⊆ V ∧ Valid H R P ∧ (V \ R).card + cost P = T.card := by
  obtain ⟨R,r,P,v,c⟩ := barrier sim
  obtain ⟨T,t⟩ := topExists H
  refine ⟨T,R,P,t,r,v,?_⟩
  rw [t.size]
  exact le_antisymm c ((rankMono (saturation (Subset.refl H) v).1).trans
    (matchingCap sim (Subset.refl H) v))

theorem exactProfile (sim : Simple V Z) (mask : E ⊆ Z) :
    m < separatorCap V E Z b ↔
    ∃ H, H ⊆ Z ∧ E ⊆ H ∧ rank H < b ∧ m ≤ H.card :=
  matchingIff sim mask (barriers sim E)

theorem exactWidth (sim : Simple V Z) (mask : E ⊆ Z) :
    Cross.width N D F E Z q =
      max (labelCap V E Z (N-F-D)) (separatorCap V E Z (N-F-q)) :=
  widthEq sim mask (barriers sim E)

theorem exactSafe {s : ℕ} {K : ℕ → Prop} (sim : Simple V Z) (mask : E ⊆ Z)
    (lo : E.card ≤ m) (hi : m ≤ Z.card) :
    (∃ H, E ⊆ H ∧ H ⊆ Z ∧ H.card = m ∧ Fill.Safe N s D F K H) ↔
    ∀ q ∈ Cross.holes N s D F K Z,
      m < max (q-D) (max (labelCap V E Z (N-F-D)) (separatorCap V E Z (N-F-q))) :=
  exactSize sim mask (barriers sim E) lo hi

theorem exactExclusion (mask : E ⊆ Z) (sim : Simple V Z) :
    (∃ s, Closed E Z V j m s ∧ ∀ p, ¬ s ∅ 0 p) ↔
    ¬ ∃ H, H ⊆ Z ∧ E ⊆ H ∧ rank H ≤ j ∧ m ≤ H.card :=
  exclusionIff mask sim (barriers sim E)

end
end IntervalCertificates.Acoustic.Capacity.Berge
