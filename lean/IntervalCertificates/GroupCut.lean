import IntervalCertificates.GroupCross

/- Partitioning a label set in the presence of compulsory and allowed edges.
   The sets of labels, blocks and edges are actual finite sets. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section

variable {E Z P : Edges} {A B R : Finset ℕ} {i : ℕ}

def inside (Z : Edges) (R : Finset ℕ) := Z.filter fun e => e ⊆ R

def internalEdges (Z P : Edges) := P.biUnion (inside Z)

def cost (P : Edges) := ∑ A ∈ P, A.card / 2

def Proper (Z : Edges) := ∀ e ∈ Z, e.Nonempty

structure Valid (E : Edges) (R : Finset ℕ) (P : Edges) : Prop where
  blocks : ∀ A ∈ P, A.Nonempty ∧ A ⊆ R
  covers : ∀ x ∈ R, ∃ A ∈ P, x ∈ A
  unique : ∀ x A B, A ∈ P → B ∈ P → x ∈ A → x ∈ B → A = B
  keeps : ∀ e ∈ E, e ⊆ R → ∃ A ∈ P, e ⊆ A

structure Split (E : Edges) (R : Finset ℕ) (i : ℕ) (A : Finset ℕ) : Prop where
  anchor : i ∈ A
  sub : A ⊆ R
  respects : ∀ e ∈ E, e ⊆ R → e ⊆ A ∨ e ⊆ R \ A

theorem edgeTest (mask : E ⊆ Z) (sub : A ⊆ R) (hit : i ∈ A) :
    Split E R i A ↔ inside E R ⊆ inside Z A ∪ inside Z (R \ A) := by
  constructor
  · intro w e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    rcases w.respects e a b with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mask a,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mask a,h⟩)
  · intro w
    refine ⟨hit,sub,?_⟩
    intro e he l
    rcases mem_union.mp (w (mem_filter.mpr ⟨he,l⟩)) with h | h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2

theorem uniqueBlock (v : Valid E R P) (hi : i ∈ R) :
    ∃! A, A ∈ P ∧ i ∈ A := by
  obtain ⟨A,a,b⟩ := v.covers i hi
  exact ⟨A,⟨a,b⟩,fun B h => v.unique i B A h.1 a h.2 b⟩

theorem peelBlock (proper : Proper E) (v : Valid E R P) (a : A ∈ P) (hit : i ∈ A) :
    Split E R i A ∧ Valid E (R \ A) (P.erase A) := by
  have rest : ∀ B ∈ P.erase A, B ⊆ R \ A := by
    intro B hb x hx
    obtain ⟨ne,b⟩ := mem_erase.mp hb
    exact mem_sdiff.mpr ⟨(v.blocks B b).2 hx,fun ha => ne (v.unique x B A b a hx ha)⟩
  refine ⟨⟨hit,(v.blocks A a).2,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · intro e he s
    obtain ⟨B,b,h⟩ := v.keeps e he s
    by_cases eq : B = A
    · exact Or.inl (eq ▸ h)
    · exact Or.inr (h.trans (rest B (mem_erase.mpr ⟨eq,b⟩)))
  · intro B b
    exact ⟨(v.blocks B (mem_erase.mp b).2).1,rest B b⟩
  · intro x hx
    obtain ⟨r,out⟩ := mem_sdiff.mp hx
    obtain ⟨B,b,h⟩ := v.covers x r
    exact ⟨B,mem_erase.mpr ⟨fun eq => out (eq ▸ h),b⟩,h⟩
  · intro x B C b c
    exact v.unique x B C (mem_erase.mp b).2 (mem_erase.mp c).2
  · intro e he s
    obtain ⟨B,b,h⟩ := v.keeps e he (s.trans sdiff_subset)
    obtain ⟨x,hx⟩ := proper e he
    exact ⟨B,mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (s hx)).2 (eq ▸ h hx),b⟩,h⟩

theorem joinBlock (cut : Split E R i A) (v : Valid E (R \ A) P) :
    A ∉ P ∧ Valid E R (insert A P) := by
  have outside : ∀ B ∈ P, ∀ x ∈ B, x ∉ A :=
    fun B b _ h => (mem_sdiff.mp ((v.blocks B b).2 h)).2
  refine ⟨fun a => outside A a _ cut.anchor cut.anchor,⟨?_,?_,?_,?_⟩⟩
  · intro B b
    rcases mem_insert.mp b with rfl | b
    · exact ⟨⟨_,cut.anchor⟩,cut.sub⟩
    · exact ⟨(v.blocks B b).1,(v.blocks B b).2.trans sdiff_subset⟩
  · intro x hx
    by_cases h : x ∈ A
    · exact ⟨A,mem_insert_self _ _,h⟩
    obtain ⟨B,b,u⟩ := v.covers x (mem_sdiff.mpr ⟨hx,h⟩)
    exact ⟨B,mem_insert_of_mem b,u⟩
  · intro x B C b c u w
    rcases mem_insert.mp b with eq | b <;> rcases mem_insert.mp c with r | c
    · exact eq.trans r.symm
    · exact (outside C c x w (eq ▸ u)).elim
    · exact (outside B b x u (r ▸ w)).elim
    · exact v.unique x B C b c u w
  · intro e he s
    rcases cut.respects e he s with h | h
    · exact ⟨A,mem_insert_self _ _,h⟩
    obtain ⟨B,b,u⟩ := v.keeps e he h
    exact ⟨B,mem_insert_of_mem b,u⟩

theorem unionCount (proper : Proper Z) (v : Valid E (R \ A) P) :
    (internalEdges Z (insert A P)).card = (inside Z A).card + (internalEdges Z P).card := by
  rw [internalEdges, biUnion_insert, card_union_of_disjoint]
  rw [internalEdges]
  apply Finset.disjoint_left.mpr
  intro e he h
  obtain ⟨B,b,q⟩ := mem_biUnion.mp h
  obtain ⟨z,s⟩ := mem_filter.mp he
  obtain ⟨x,hx⟩ := proper e z
  exact (mem_sdiff.mp ((v.blocks B b).2 ((mem_filter.mp q).2 hx))).2 (s hx)

theorem internalBounds (mask : E ⊆ Z) (v : Valid E R P) :
    inside E R ⊆ internalEdges Z P ∧ internalEdges Z P ⊆ inside Z R := by
  constructor
  · intro e h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨A,r,w⟩ := v.keeps e a b
    exact mem_biUnion.mpr ⟨A,r,mem_filter.mpr ⟨mask a,w⟩⟩
  · intro e h
    obtain ⟨A,r,w⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.trans (v.blocks A r).2⟩

end
end IntervalCertificates.Acoustic.Capacity.Cut
