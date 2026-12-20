import IntervalCertificates.GroupBergeCounts

/- Exact incident-label completion at the matching threshold of a
   nonempty source-count interval. All extensions retain the specified
   edges, including the chosen matching. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section

variable {V : Finset ℕ} {H A L T : Edges} {N F t r : ℕ}

def required (N F : ℕ) (H : Edges) := N-F-firstCount N F H

def quotaCost (t : ℕ) (A : Edges) := A.card + (t - (verts A).card)

theorem labelsMono (s : A ⊆ H) : verts A ⊆ verts H :=
  biUnion_subset_biUnion_of_subset_left id s

theorem requiredMin (N F : ℕ) (H : Edges) :
    required N F H = min (rank H) ((N-F)/2) := by
  unfold required firstCount rank
  omega

theorem matchingOfSize (sim : Simple V H) (le : r ≤ rank H) :
    ∃ T, T ⊆ H ∧ Packed id T ∧ T.card = r := by
  obtain ⟨M,m⟩ := topExists H
  obtain ⟨T,_,sub,sz⟩ := exists_subsuperset_card_eq (empty_subset M)
    (by simp : (∅ : Edges).card ≤ r) (le.trans m.size.ge)
  have ms : Simple V M := fun e he => sim e (m.sub he)
  have two := twoSlots id T fun _ h => (ms _ (sub h)).2.le
  exact ⟨T,sub.trans m.sub,le_antisymm two (packedLower ms (packed m) sub),sz⟩

/-- At most one new edge per missing label is always sufficient. -/
theorem extendLabels (sub : A ⊆ H) (enough : t ≤ (verts H).card) :
    ∃ L, A ⊆ L ∧ L ⊆ H ∧ t ≤ (verts L).card ∧ L.card ≤ quotaCost t A := by
  suffices ∀ d : ℕ, ∀ B : Edges, B ⊆ H → t ≤ (verts B).card + d →
      ∃ L, B ⊆ L ∧ L ⊆ H ∧ t ≤ (verts L).card ∧ L.card ≤ B.card + d from
    this (t - (verts A).card) A sub (by omega)
  intro d
  induction d with
  | zero =>
    intro B b e
    exact ⟨B,Subset.refl _,b,by simpa using e,le_rfl⟩
  | succ d ih =>
    intro B b e
    by_cases ok : t ≤ (verts B).card
    · exact ⟨B,Subset.refl _,b,ok,by omega⟩
    have missing : ¬ verts H ⊆ verts B := fun h => ok (enough.trans (card_le_card h))
    obtain ⟨x,hx,out⟩ := not_subset.mp missing
    obtain ⟨u,hu,xu⟩ := mem_biUnion.mp hx
    have more : (verts B).card < (verts (insert u B)).card :=
      card_lt_card ⟨labelsMono (subset_insert _ _),fun back =>
        out (back (mem_biUnion.mpr ⟨u,mem_insert_self _ _,xu⟩))⟩
    obtain ⟨L,l,h,v,w⟩ := ih (insert u B) (insert_subset hu b) (by omega)
    have c := card_insert_le u B
    exact ⟨L,(subset_insert _ _).trans l,h,v,by omega⟩

/-- A maximum matching in the compulsory core prevents any additional
    edge from supplying two new labels. -/
theorem onePerEdge (sim : Simple V H) (a : Top H T) (keep : T ⊆ A)
    (sub : A ⊆ L) (high : L ⊆ H) :
    (verts L).card ≤ (verts A).card + (L.card - A.card) := by
  have one (e : Finset ℕ) (he : e ∈ L \ A) : (e \ verts A).card ≤ 1 := by
    have member := high (mem_sdiff.mp he).1
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (sim _ member).2
    have missed : ¬ ({x,y} : Finset ℕ) ⊆ {x,y} \ verts A := by
      intro all
      exact (netOf sim).independent a.sub a.size a.cov
        (fun h => (mem_sdiff.mp (all (mem_insert_self ..))).2 (labelsMono keep h))
        (fun h => (mem_sdiff.mp (all (mem_insert_of_mem (mem_singleton_self _)))).2
          (labelsMono keep h)) member
    have small := card_lt_card (show ({x,y} : Finset ℕ) \ verts A ⊂ {x,y} from
      ⟨sdiff_subset,missed⟩)
    rwa [(sim _ member).2,Nat.lt_succ_iff] at small
  have cover : verts L ⊆ verts A ∪ (L \ A).biUnion (fun e => e \ verts A) := by
    intro x hx
    by_cases h : x ∈ verts A
    · exact mem_union_left _ h
    obtain ⟨e,he,xm⟩ := mem_biUnion.mp hx
    have out : e ∉ A := fun z => h (mem_biUnion.mpr ⟨e,z,xm⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨e,mem_sdiff.mpr ⟨he,out⟩,mem_sdiff.mpr ⟨xm,h⟩⟩)
  refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum one).trans (by simp [card_sdiff_of_subset sub]))

theorem quotaNecessary (sim : Simple V H) (keep : T ⊆ A) (pack : Packed id T)
    (sz : T.card = required N F H) (sub : A ⊆ L) (high : L ⊆ H)
    (bound : t ≤ N-F) (quota : t ≤ (verts L).card) : quotaCost t A ≤ L.card := by
  have le := card_le_card sub
  change (verts T).card = 2 * T.card at pack
  rw [requiredMin] at sz
  unfold quotaCost
  by_cases full : T.card = rank H
  · have a : Top H T :=
      ⟨keep.trans (sub.trans high),full,by rw [pack,full]⟩
    have one := onePerEdge sim a keep sub high
    omega
  have labels := card_le_card (labelsMono keep)
  by_cases equal : A = L
  · subst A
    omega
  have strict := card_lt_card (show A ⊂ L from
    ⟨sub,fun h => equal (Subset.antisymm sub h)⟩)
  omega

/-- Exact feasibility for every requested cardinality and fixed core. -/
theorem quotaIff {m : ℕ} (sim : Simple V H) (keep : T ⊆ A) (pack : Packed id T)
    (sz : T.card = required N F H) (sub : A ⊆ H) (bound : t ≤ N-F)
    (enough : t ≤ (verts H).card) :
    (∃ L, A ⊆ L ∧ L ⊆ H ∧ t ≤ (verts L).card ∧ L.card = m) ↔
      quotaCost t A ≤ m ∧ m ≤ H.card := by
  constructor
  · rintro ⟨L,a,h,v,rfl⟩
    exact ⟨quotaNecessary sim keep pack sz a h bound v,card_le_card h⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨B,b,h,v,c⟩ := extendLabels sub enough
    obtain ⟨L,l,u,eq⟩ := exists_subsuperset_card_eq h (c.trans lo) hi
    exact ⟨L,b.trans l,u,v.trans (card_le_card (labelsMono l)),eq⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge
