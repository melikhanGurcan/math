import IntervalCertificates.GroupMaskSearch

/- A single missing count can witness the loss of all larger sizes. -/
namespace IntervalCertificates.Acoustic.Capacity.Mask
open Finset Isolated Fill
noncomputable section

variable {A H U : Edges} {N s D F p q m : ℕ} {K : ℕ → Prop}

/-- At an impossible cardinality, the largest available gap obstructs
    every graph of at least that size. The installed set need not be safe. -/
theorem obstruction (sub : A ⊆ U) (lo : A.card ≤ m) (hi : m ≤ U.card)
    (noneSafe : ∀ H, A ⊆ H → H ⊆ U → H.card = m → ¬ Safe N s D F K H) :
    ∃ q, Gap N s D F K m q ∧ (∀ p, Gap N s D F K m p → p ≤ q) ∧
      ∀ H, A ⊆ H → H ⊆ U → m ≤ H.card → Fits N s D F (profile H) q := by
  rcases lastGap (N:=N) (s:=s) (D:=D) (F:=F) (K:=K) (m:=m) with empty | h
  · obtain ⟨H,a,b,eq⟩ := exists_subsuperset_card_eq sub lo hi
    exact False.elim (noneSafe H a b eq (noGap (by rw [eq]; exact empty)))
  obtain ⟨q,gap,top⟩ := h
  refine ⟨q,gap,top,?_⟩
  intro H a b c
  obtain ⟨V,u,v,eq⟩ := exists_subsuperset_card_eq a lo c
  have no := noneSafe V u (v.trans b) eq
  have block : ¬ ((verts V).card < N-F-D ∨ (profile V).ν < N-F-q) := by
    apply mt (cutoff (H:=V) (N:=N) (s:=s) (D:=D) (F:=F) (K:=K) (q:=q)
      (by rw [eq]; exact gap) (by rw [eq]; exact top)).mpr no
  obtain ⟨_,l,r,d⟩ := gap
  apply retain v le_rfl
  exact hit.mpr ⟨l,r,by omega,by omega,by omega⟩

/-- The testing graphs for the individual gaps may be entirely different. -/
theorem separate (sub : A ⊆ U) (lo : A.card ≤ m) (hi : m ≤ U.card) :
    (∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ Safe N s D F K H) ↔
    ∀ q, Gap N s D F K m q →
      ∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ ¬ Fits N s D F (profile H) q := by
  constructor
  · rintro ⟨H,a,b,eq,ok⟩ q gap
    exact ⟨H,a,b,eq,fun hitQ => gap.1 (ok q hitQ)⟩
  intro perCount
  by_contra bad
  have no : ∀ H, A ⊆ H → H ⊆ U → H.card = m → ¬ Safe N s D F K H :=
    fun H a b eq ok => bad ⟨H,a,b,eq,ok⟩
  obtain ⟨q,gap,_,all⟩ := obstruction sub lo hi no
  obtain ⟨H,a,b,eq,miss⟩ := perCount q gap
  exact miss (all H a b eq.ge)

theorem avoidBound (bad : ¬ K q) :
    Fill.ceiling N s D F K A U ≤ Fill.ceiling N s D F (fun p => p ≠ q) A U := by
  apply boundIff.mpr
  intro H a b ok
  exact ceilingBound a b (fun p fits eq => bad (eq ▸ ok p fits))

/-- When the mask is not attained and the cardinality ceiling is strictly
    smaller, deleting every restriction except one preserves the ceiling.
    The ceiling of an empty family is zero, as in Fill.ceiling. -/
theorem single (sub : A ⊆ U) (short : Fill.ceiling N s D F K A U < U.card) :
    ∃ q, Gap N s D F K U.card q ∧
      (∀ H, A ⊆ H → H ⊆ U → Fill.ceiling N s D F K A U < H.card →
        Fits N s D F (profile H) q) ∧
      Fill.ceiling N s D F (fun p => p ≠ q) A U = Fill.ceiling N s D F K A U := by
  let z := Fill.ceiling N s D F K A U
  let m := max A.card (z+1)
  have low : A.card ≤ m := le_max_left _ _
  have high : m ≤ U.card := max_le (card_le_card sub) short
  have no : ∀ H, A ⊆ H → H ⊆ U → H.card = m → ¬ Safe N s D F K H := by
    intro H a b eq ok
    have ub : H.card ≤ z := ceilingBound a b ok
    unfold m at eq
    omega
  obtain ⟨q,gap,_,all⟩ := obstruction sub low high no
  have bigger : ∀ H, A ⊆ H → H ⊆ U → z < H.card → Fits N s D F (profile H) q :=
    fun H a b h => all H a b (max_le (card_le_card a) h)
  refine ⟨q,⟨gap.1,gap.2.1,gap.2.2.1,gap.2.2.2.trans high⟩,bigger,
    le_antisymm ?_ (avoidBound gap.1)⟩
  apply boundIff.mpr
  intro H a b ok
  by_contra! lt
  exact ok q (bigger H a b lt) rfl

/-- Include the full mask size, even when there are no relevant gaps. -/
theorem minimum (sub : A ⊆ U) :
    IsLeast {m : ℕ | m = U.card ∨ ∃ q, Gap N s D F K U.card q ∧
      m = Fill.ceiling N s D F (fun p => p ≠ q) A U} (Fill.ceiling N s D F K A U) := by
  constructor
  · by_cases eq : Fill.ceiling N s D F K A U = U.card
    · exact Or.inl eq
    obtain ⟨q,gap,_,h⟩ := single sub (lt_of_le_of_ne maskBound eq)
    exact Or.inr ⟨q,gap,h.symm⟩
  rintro m (rfl | ⟨q,gap,rfl⟩)
  · exact maskBound
  exact avoidBound gap.1

/-- A deletion-minimal conflict has at most s edges. This also covers
    witnesses obtained by testing single-edge deletions in any order. -/
theorem width {W : Edges} (legal : Pairs W) (bad : ¬ Safe N s D F K W)
    (critical : ∀ e ∈ W, Safe N s D F K (W.erase e)) :
    ∃ q, ¬ K q ∧ Witness N s D F q W ∧ W.card ≤ q ∧ q ≤ s := by
  obtain ⟨q,V,sub,h,w,_,no⟩ := conflict legal bad
  have le : W ⊆ V := by
    intro e he
    by_contra out
    have a : V ⊆ W.erase e := by
      intro f hf
      exact mem_erase.mpr ⟨fun eq => out (eq ▸ hf),sub hf⟩
    exact no (down a le_rfl (critical e he))
  have eq := Subset.antisymm sub le
  subst V
  exact ⟨q,h,w,w.2.1,w.1⟩

/-- The same gap suffices for every size. It need not preserve the actual
    sets of feasible graphs. The statement includes infeasibility and zero. -/
theorem uniform (sub : A ⊆ U) (bad : ¬ Safe N s D F K U) :
    ∃ q, Gap N s D F K U.card q ∧ ∀ m,
      (∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ Safe N s D F K H) ↔
      (∃ H, A ⊆ H ∧ H ⊆ U ∧ H.card = m ∧ ¬ Fits N s D F (profile H) q) := by
  by_cases ok : Safe N s D F K A
  · have short : Fill.ceiling N s D F K A U < U.card := by
      by_contra! large
      obtain ⟨H,_,b,eq,safe⟩ := slot sub ok (card_le_card sub) large
      exact bad (eq_of_subset_of_card_le b eq.ge ▸ safe)
    obtain ⟨q,gap,block,_⟩ := single sub short
    refine ⟨q,gap,?_⟩
    intro m
    constructor
    · rintro ⟨H,a,b,eq,safe⟩
      exact ⟨H,a,b,eq,fun fit => gap.1 (safe q fit)⟩
    rintro ⟨H,a,b,rfl,absent⟩
    exact slot sub ok (card_le_card a) (le_of_not_gt fun gt => absent (block H a b gt))
  unfold Safe at ok
  push Not at ok
  obtain ⟨q,h,no⟩ := ok
  obtain ⟨l,r,d,_⟩ := hit.mp (retain sub le_rfl h)
  refine ⟨q,⟨no,l,r,d⟩,?_⟩
  intro m
  constructor
  · rintro ⟨H,a,b,eq,safe⟩
    exact ⟨H,a,b,eq,fun fit => no (safe q fit)⟩
  rintro ⟨H,a,_,_,absent⟩
  exact False.elim (absent (retain a le_rfl h))

end
end IntervalCertificates.Acoustic.Capacity.Mask
