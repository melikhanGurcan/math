import IntervalCertificates.GroupMask

/- A size-independent test with at most two forbidden counts. All natural
   capacities in the two profiles are shifted by one, so that zero means
   there is no witness, even of size zero. -/
namespace IntervalCertificates.Acoustic.Capacity.Cross

open Finset Isolated Budget Fill
noncomputable section

variable {A U H : Edges} {N s D F q m : ℕ} {K : ℕ → Prop}

/-- Missing an incident label quota or missing the matching threshold. -/
def Escape (N D F q : ℕ) (H : Edges) : Prop :=
  (verts H).card < N-F-D ∨ (profile H).ν < N-F-q

def choices (N D F : ℕ) (A U : Edges) (q : ℕ) : Finset Edges := by
  classical
  exact U.powerset.filter fun H => A ⊆ H ∧ Escape N D F q H

def width (N D F : ℕ) (A U : Edges) (q : ℕ) : ℕ :=
  (choices N D F A U q).sup (fun H => H.card + 1)

theorem memChoices : H ∈ choices N D F A U q ↔
    H ⊆ U ∧ A ⊆ H ∧ Escape N D F q H := by
  classical
  simp only [choices, mem_filter, mem_powerset]

theorem widthIff : m < width N D F A U q ↔
    ∃ H, H ⊆ U ∧ A ⊆ H ∧ Escape N D F q H ∧ m ≤ H.card := by
  classical
  constructor
  · intro big
    by_contra no
    apply (not_le.mpr big)
    apply Finset.sup_le
    intro H h
    obtain ⟨u,a,e⟩ := memChoices.mp h
    exact Nat.lt_of_not_ge (fun z => no ⟨H,u,a,e,z⟩)
  · rintro ⟨H,u,a,e,z⟩
    have hi : H.card + 1 ≤ width N D F A U q :=
      le_sup (f := fun T : Edges => T.card + 1) (memChoices.mpr ⟨u,a,e⟩)
    omega

theorem falling (N D F : ℕ) (A U : Edges) : Antitone (width N D F A U) := by
  intro p r h
  by_contra! bad
  obtain ⟨H,u,a,e,z⟩ := widthIff.mp bad
  have e' : Escape N D F p H := by
    unfold Escape at *
    omega
  exact (lt_irrefl _) (widthIff.mpr ⟨H,u,a,e',z⟩)

def holes (N s D F : ℕ) (K : ℕ → Prop) (U : Edges) : Finset ℕ := by
  classical
  exact (range (s+1)).filter (Mask.Gap N s D F K U.card)

theorem holeIff : q ∈ holes N s D F K U ↔ Mask.Gap N s D F K U.card q := by
  classical
  unfold holes
  rw [mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.2.2.1,h⟩⟩

/-- The same two profiles work for every target and final cap. -/
def limit (N D F : ℕ) (A U : Edges) (q : ℕ) : ℕ :=
  max (q-D) (width N D F A U q)

theorem sizeIff (mask : A ⊆ U) (lo : A.card ≤ m) (hi : m ≤ U.card) :
    (∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ Safe N s D F K H) ↔
    ∀ q ∈ holes N s D F K U, m < limit N D F A U q := by
  classical
  constructor
  · rintro ⟨H,a,u,r,ok⟩ q hq
    obtain ⟨miss,l,b,_⟩ := holeIff.mp hq
    unfold limit
    by_cases d : m < q-D
    · exact lt_of_lt_of_le d (le_max_left _ _)
    have e : Escape N D F q H := by
      by_contra no
      unfold Escape at no
      exact miss (ok q (Mask.hit.mpr ⟨l,b,by omega,by omega,by omega⟩))
    exact lt_of_lt_of_le (widthIff.mpr ⟨H,u,a,e,r.ge⟩) (le_max_right _ _)
  · intro all
    rcases Mask.lastGap (N:=N) (s:=s) (D:=D) (F:=F) (K:=K) (m:=m) with none | ⟨q,h,last⟩
    · obtain ⟨H,a,u,r⟩ := exists_subsuperset_card_eq mask lo hi
      exact ⟨H,a,u,r,Mask.noGap (by rw [r]; exact none)⟩
    obtain ⟨miss,l,b,d⟩ := h
    have big := all q (holeIff.mpr ⟨miss,l,b,d.trans hi⟩)
    unfold limit at big
    have high : m < width N D F A U q := by omega
    obtain ⟨H,u,a,e,z⟩ := widthIff.mp high
    obtain ⟨T,i,j,r⟩ := exists_subsuperset_card_eq a lo z
    refine ⟨T,i,j.trans u,r,?_⟩
    intro p hit
    by_contra bad
    obtain ⟨l',b',d',_,_⟩ := Mask.hit.mp hit
    have le := last p ⟨bad,l',b',d'.trans r.le⟩
    obtain ⟨_,_,_,v,w⟩ := Mask.hit.mp (retain j le_rfl hit)
    unfold Escape at e
    omega

/-- Last strict-left and first weak-right holes are sufficient. The
    conclusion also covers ties, an empty list and one-sided lists. -/
theorem crossing (N D F : ℕ) (A U : Edges) (Q : Finset ℕ) :
    ∃ P : Finset ℕ, P ⊆ Q ∧ P.card ≤ 2 ∧
      (∀ q ∈ Q, ∃ p ∈ P, limit N D F A U p ≤ limit N D F A U q) ∧
      (∀ p ∈ P, (p-D < width N D F A U p ∧
          ∀ q ∈ Q, q-D < width N D F A U q → q ≤ p) ∨
        (width N D F A U p ≤ p-D ∧
          ∀ q ∈ Q, width N D F A U q ≤ q-D → p ≤ q)) := by
  classical
  let w := width N D F A U
  let left := Q.filter (fun q => q-D < w q)
  let right := Q.filter (fun q => w q ≤ q-D)
  let L := left.filter (fun p => ∀ q ∈ left, q ≤ p)
  let R := right.filter (fun p => ∀ q ∈ right, p ≤ q)
  have smallL : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact le_antisymm ((mem_filter.mp hb).2 a (mem_filter.mp ha).1)
      ((mem_filter.mp ha).2 b (mem_filter.mp hb).1)
  have smallR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact le_antisymm ((mem_filter.mp ha).2 b (mem_filter.mp hb).1)
      ((mem_filter.mp hb).2 a (mem_filter.mp ha).1)
  refine ⟨L ∪ R,?_,(card_union_le L R).trans (by omega),?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with l | r
    · exact (mem_filter.mp (mem_filter.mp l).1).1
    · exact (mem_filter.mp (mem_filter.mp r).1).1
  · intro q hq
    rcases lt_or_ge (q-D) (w q) with l | r
    · have i : q ∈ left := mem_filter.mpr ⟨hq,l⟩
      obtain ⟨p,hp,top⟩ := exists_max_image left id ⟨q,i⟩
      have z : p ∈ L := mem_filter.mpr ⟨hp,top⟩
      refine ⟨p,mem_union.mpr (.inl z),?_⟩
      have v : p-D < width N D F A U p := (mem_filter.mp hp).2
      exact max_le (v.le.trans ((falling N D F A U (show q ≤ p from top q i)).trans
        (le_max_right _ _))) ((falling N D F A U (show q ≤ p from top q i)).trans (le_max_right _ _))
    · have i : q ∈ right := mem_filter.mpr ⟨hq,r⟩
      obtain ⟨p,hp,bot⟩ := exists_min_image right id ⟨q,i⟩
      have z : p ∈ R := mem_filter.mpr ⟨hp,bot⟩
      refine ⟨p,mem_union.mpr (.inr z),?_⟩
      have v : width N D F A U p ≤ p-D := (mem_filter.mp hp).2
      have d := Nat.sub_le_sub_right (show p ≤ q from bot q i) D
      exact max_le (d.trans (le_max_left _ _)) (v.trans (d.trans (le_max_left _ _)))
  · intro p hp
    rcases mem_union.mp hp with l | r
    · obtain ⟨a,b⟩ := mem_filter.mp l
      exact Or.inl ⟨(mem_filter.mp a).2,fun q hq i => b q (mem_filter.mpr ⟨hq,i⟩)⟩
    · obtain ⟨a,b⟩ := mem_filter.mp r
      exact Or.inr ⟨(mem_filter.mp a).2,fun q hq i => b q (mem_filter.mpr ⟨hq,i⟩)⟩

/-- One pair of tests works simultaneously for all proposed local sizes. -/
theorem two (N s D F : ℕ) (K : ℕ → Prop) (mask : A ⊆ U) :
    ∃ P : Finset ℕ, P ⊆ holes N s D F K U ∧ P.card ≤ 2 ∧
      ∀ m, A.card ≤ m → m ≤ U.card →
        ((∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ Safe N s D F K H) ↔
         ∀ p ∈ P, m < limit N D F A U p) := by
  obtain ⟨P,sub,small,dom,_⟩ := crossing N D F A U (holes N s D F K U)
  refine ⟨P,sub,small,fun m lo hi => ?_⟩
  rw [sizeIff mask lo hi]
  constructor
  · exact fun all p hp => all p (sub hp)
  intro all q hq
  obtain ⟨p,hp,le⟩ := dom q hq
  exact lt_of_lt_of_le (all p hp) le

end
end IntervalCertificates.Acoustic.Capacity.Cross
