import IntervalCertificates.GroupFamily
import IntervalCertificates.GroupPacking

namespace IntervalCertificates.Acoustic.Capacity.Fill
open Finset Isolated Budget
noncomputable section

/-- An actual family of unordered pairs, with no relabelling between designs. -/
def profile (A : Edges) : Group :=
  ⟨A.card, (verts A).card, (maxPairs id A).choose.card⟩

variable {A B U : Edges} {n g N D F s M q : ℕ} {K : ℕ → Prop}

theorem validProfile (sub : A ⊆ (range n).powersetCard 2) :
    Graph n (profile A) :=
  Construction.familyGraph sub (maxPairs id A).choose_spec

/-- Adding edges never removes an old count, even if more sites may pulse. -/
theorem retain (sub : A ⊆ B) (more : M ≤ s)
    (hit : Fits N M D F (profile A) q) : Fits N s D F (profile B) q := by
  have ha := (maxPairs id A).choose_spec
  have hb := (maxPairs id B).choose_spec
  have em := card_le_card sub
  have ev : (verts A).card ≤ (verts B).card := by
    apply card_le_card
    intro x hx
    obtain ⟨e,he,p⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e,sub he,p⟩
  have en := hb.2.2 _ (ha.1.trans sub) ha.2.1
  unfold Fits Admitted profile at hit ⊢
  dsimp at hit ⊢
  omega

def Safe (N s D F : ℕ) (K : ℕ → Prop) (A : Edges) : Prop :=
  ∀ q, Fits N s D F (profile A) q → K q

theorem down (sub : A ⊆ B) (more : M ≤ s) (ok : Safe N s D F K B) :
    Safe N M D F K A :=
  fun q h => ok q (retain sub more h)

/-- The ceiling for one slot. U is the installation mask for that slot. -/
def ceiling (N s D F : ℕ) (K : ℕ → Prop) (A U : Edges) : ℕ := by
  classical
  exact (U.powerset.filter fun T => A ⊆ T ∧ Safe N s D F K T).sup card

theorem ceilingBound (sub : A ⊆ B) (allowed : B ⊆ U) (ok : Safe N s D F K B) :
    B.card ≤ ceiling N s D F K A U := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr allowed, sub, ok⟩)

theorem slot (mask : A ⊆ U) (ok : Safe N s D F K A) {p : ℕ}
    (lo : A.card ≤ p) (hi : p ≤ ceiling N s D F K A U) :
    ∃ B, A ⊆ B ∧ B ⊆ U ∧ B.card = p ∧ Safe N s D F K B := by
  classical
  let Q := U.powerset.filter fun T => A ⊆ T ∧ Safe N s D F K T
  have ne : Q.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr mask,Subset.refl _,ok⟩⟩
  obtain ⟨T,ht,mx⟩ := exists_max_image Q card ne
  have b : p ≤ T.card := hi.trans (Finset.sup_le mx)
  obtain ⟨h,a,t⟩ := mem_filter.mp ht
  obtain ⟨X,u,v,z⟩ := exists_subsuperset_card_eq a lo b
  exact ⟨X,u,v.trans (mem_powerset.mp h),z,down v le_rfl t⟩

variable {E W : ℕ → Edges}

/-- Extend a labelled installation without moving a site. The union of the
    contributions at the final total must equal K, including all its gaps. -/
def Extend (g N s D F : ℕ) (K : ℕ → Prop) (E W : ℕ → Edges) : Prop :=
  ∃ H : ℕ → Edges, (∀ i < g, E i ⊆ H i ∧ H i ⊆ W i) ∧
    (∑ i ∈ range g, (H i).card) = s ∧
    ∀ q, Counts g N s D F (profile ∘ H) q ↔ K q

/-- Exact extension test. It does not require the target to be an interval.
    Tests of old edges and slot maxima both use the proposed final total. -/
theorem criterion (mask : ∀ i < g, E i ⊆ W i)
    (size : (∑ i ∈ range g, (E i).card) = M)
    (base : ∀ q, Counts g N M D F (profile ∘ E) q ↔ K q) (more : M ≤ s) :
    Extend g N s D F K E W ↔ (∀ i < g, Safe N s D F K (E i)) ∧
      s ≤ ∑ i ∈ range g, ceiling N s D F K (E i) (W i) := by
  constructor
  · rintro ⟨H,sub,total,yes⟩
    have h (i : ℕ) (hi : i < g) : Safe N s D F K (H i) :=
      fun q hit => (yes q).mp ⟨i,hi,hit⟩
    refine ⟨fun i hi => down (sub i hi).1 le_rfl (h i hi), ?_⟩
    apply le_trans total.ge
    exact sum_le_sum fun i hi => ceilingBound (sub i (mem_range.mp hi)).1
      (sub i (mem_range.mp hi)).2 (h i (mem_range.mp hi))
  rintro ⟨safe,upper⟩
  obtain ⟨y,hy,tot⟩ := allocate (f := fun i => (E i).card)
    (h := fun i => ceiling N s D F K (E i) (W i))
    (fun i hi => ceilingBound (Subset.refl _) (mask i hi) (safe i hi))
    (size.le.trans more) upper
  have chooseSlot (i : ℕ) : ∃ B, i < g →
      E i ⊆ B ∧ B ⊆ W i ∧ B.card = y i ∧ Safe N s D F K B := by
    by_cases hi : i < g
    · obtain ⟨B,h⟩ := slot (mask i hi) (safe i hi) (hy i hi).1 (hy i hi).2
      exact ⟨B,fun _ => h⟩
    exact ⟨∅,fun h => False.elim (hi h)⟩
  choose H h using chooseSlot
  refine ⟨H,fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩,?_,?_⟩
  · exact (sum_congr rfl fun i hi => (h i (mem_range.mp hi)).2.2.1).trans tot
  intro q
  constructor
  · rintro ⟨i,hi,hit⟩
    exact (h i hi).2.2.2 q hit
  intro k
  obtain ⟨i,hi,hit⟩ := (base q).mpr k
  exact ⟨i,hi,retain (h i hi).1 more hit⟩

/-- Any intermediate installation on a successful path preserves the
    original count set. The order of the additions is immaterial. -/
theorem between {X H : ℕ → Edges} {p : ℕ}
    (base : ∀ q, Counts g N M D F (profile ∘ E) q ↔ K q)
    (last : ∀ q, Counts g N s D F (profile ∘ H) q ↔ K q)
    (bounds : ∀ i < g, E i ⊆ X i ∧ X i ⊆ H i)
    (hp : M ≤ p) (ps : p ≤ s) :
    ∀ q, Counts g N p D F (profile ∘ X) q ↔ K q := by
  intro q
  constructor
  · rintro ⟨i,hi,h⟩
    exact (last q).mp ⟨i,hi,retain (bounds i hi).2 ps h⟩
  intro h
  obtain ⟨i,hi,f⟩ := (base q).mpr h
  exact ⟨i,hi,retain (bounds i hi).1 hp f⟩

/-- Hence feasibility is an initial segment of total sizes. -/
theorem prefixClosed {p : ℕ} (size : (∑ i ∈ range g, (E i).card) = M)
    (base : ∀ q, Counts g N M D F (profile ∘ E) q ↔ K q)
    (hp : M ≤ p) (ps : p ≤ s) (last : Extend g N s D F K E W) :
    Extend g N p D F K E W := by
  obtain ⟨H,sub,tot,h⟩ := last
  refine (criterion (fun i hi => (sub i hi).1.trans (sub i hi).2) size base hp).mpr ?_
  have ok (i : ℕ) (hi : i < g) : Safe N p D F K (H i) :=
    fun q hit => (h q).mp ⟨i,hi,retain (Subset.refl _) ps hit⟩
  refine ⟨fun i hi => down (sub i hi).1 le_rfl (ok i hi), ?_⟩
  apply le_trans (ps.trans tot.ge)
  exact sum_le_sum fun i hi => ceilingBound (sub i (mem_range.mp hi)).1
    (sub i (mem_range.mp hi)).2 (ok i (mem_range.mp hi))

end
end IntervalCertificates.Acoustic.Capacity.Fill
