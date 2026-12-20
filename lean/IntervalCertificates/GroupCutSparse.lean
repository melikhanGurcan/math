import IntervalCertificates.GroupCutTable

/- Sparse trials at fixed matching budget. Only missing labels greater than
   a current label enter the invariant. The pivot is encoded by the minimum
   of the support, so it need not be sent separately. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section
open scoped Classical

variable {V R A U H : Finset ℕ} {i h j k : ℕ} {E : Edges}

def higher (V R : Finset ℕ) (x : ℕ) := (V \ R).filter fun y => x < y

structure Sparse (V : Finset ℕ) (j : ℕ) (R : Finset ℕ) (h : ℕ) : Prop where
  sub : R ⊆ V
  limit : h ≤ j
  gaps : ∀ x ∈ R, (higher V R x).card + 2*h ≤ 2*j

theorem seed (sub : R ⊆ V) (budget : (V \ R).card + h ≤ j) :
    Sparse V j R h := by
  refine ⟨sub,by omega,?_⟩
  intro x _
  have z : (higher V R x).card ≤ (V \ R).card := card_le_card (filter_subset _ _)
  omega

theorem sparseStep (s : Sparse V j R h) (hi : i ∈ A) (first : ∀ x ∈ R, i ≤ x)
    (charge : A.card / 2 ≤ h) :
    Sparse V j (R \ A) (h - A.card / 2) := by
  refine ⟨sdiff_subset.trans s.sub,(Nat.sub_le ..).trans s.limit,?_⟩
  intro x hx
  have xR := (mem_sdiff.mp hx).1
  have sub : higher V (R \ A) x ⊆ higher V R x ∪ A.erase i := by
    intro y hy
    obtain ⟨m,lt⟩ := mem_filter.mp hy
    obtain ⟨inV,out⟩ := mem_sdiff.mp m
    by_cases yR : y ∈ R
    · have ya : y ∈ A := by
        by_contra no
        exact out (mem_sdiff.mpr ⟨yR,no⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨(lt_of_le_of_lt (first x xR) lt).ne',ya⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inV,yR⟩,lt⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  rw [card_erase_of_mem hi] at b
  have := s.gaps x xR
  omega

/-- All transitions are allowed before further pruning by a target edge count. -/
inductive Reach (E : Edges) (V : Finset ℕ) (j : ℕ) : Finset ℕ → ℕ → Prop
  | root {R h} (sub : R ⊆ V) (budget : (V \ R).card + h ≤ j) : Reach E V j R h
  | descend {R h A} (fromState : Reach E V j R h) (ne : R.Nonempty)
      (pick : A ∈ options E R (R.min' ne) h) :
      Reach E V j (R \ A) (h - A.card / 2)

theorem invariant (r : Reach E V j R h) : Sparse V j R h := by
  induction r with
  | root sub b => exact seed sub b
  | @descend R h A _ ne pick ih =>
    obtain ⟨_,cut,b⟩ := mem_filter.mp pick
    exact sparseStep ih cut.anchor (fun x hx => R.min'_le x hx) b

abbrev Trial := Finset ℕ × ℕ × Finset ℕ

def Eligible (E : Edges) (V : Finset ℕ) (j : ℕ) (t : Trial) : Prop :=
  Reach E V j t.1 t.2.1 ∧ ∃ ne : t.1.Nonempty, t.2.2 ∈ options E t.1 (t.1.min' ne) t.2.1

def pivot (U : Finset ℕ) := if ne : U.Nonempty then U.min' ne else 0

def decode (V U : Finset ℕ) (h : ℕ) (H : Finset ℕ) : Trial :=
  ((V.filter (fun y => pivot U ≤ y)) \ H,h,U \ H)

theorem support (s : Sparse V j R h) (hi : i ∈ A) (sub : A ⊆ R)
    (first : ∀ x ∈ R, i ≤ x) (charge : A.card / 2 ≤ h) :
    let H := higher V R i
    let U := H ∪ A
    U ⊆ V ∧ i ∈ U ∧ pivot U = i ∧ U.card ≤ 2*j+1 ∧
      H ⊆ U.erase (pivot U) ∧ decode V U h H = (R,h,A) := by
  let H := higher V R i
  let U := H ∪ A
  have iu : i ∈ U := mem_union_right _ hi
  have ne : U.Nonempty := ⟨i,iu⟩
  have pi : pivot U = i := by
    rw [pivot,dif_pos ne]
    apply le_antisymm (U.min'_le i iu)
    rcases mem_union.mp (U.min'_mem ne) with l | r
    · exact (mem_filter.mp l).2.le
    · exact first _ (sub r)
  refine ⟨?_,iu,pi,?_,?_,?_⟩
  · exact union_subset ((filter_subset _ _).trans sdiff_subset) (sub.trans s.sub)
  · have q := card_union_le H A
    have z : H.card + 2*h ≤ 2*j := s.gaps i (sub hi)
    change (H ∪ A).card ≤ _
    omega
  · intro x hx
    change x ∈ U.erase (pivot U)
    rw [pi]
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne',mem_union_left _ hx⟩
  · have rr : V.filter (fun y => i ≤ y) \ H = R := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        obtain ⟨m,l⟩ := mem_filter.mp a
        by_contra out
        have lt : i < x := lt_of_le_of_ne l (fun eq => out (eq ▸ sub hi))
        exact b (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,out⟩,lt⟩)
      · intro hx
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨s.sub hx,first x hx⟩,
          fun p => (mem_sdiff.mp (mem_filter.mp p).1).2 hx⟩
    have aa : U \ H = A := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        exact (mem_union.mp a).resolve_left b
      · intro hx
        exact mem_sdiff.mpr ⟨mem_union_right _ hx,
          fun p => (mem_sdiff.mp (mem_filter.mp p).1).2 (sub hx)⟩
    change decode V U h H = _
    rw [decode,pi,rr,aa]

def marked (V U : Finset ℕ) (h : ℕ) :=
  (U.erase (pivot U)).powerset.image (decode V U h)

def pool (V : Finset ℕ) (h k : ℕ) :=
  (V.powersetCard (k+1)).biUnion (fun U => marked V U h)

def trials (V : Finset ℕ) (j : ℕ) :=
  (range (j+1)).biUnion fun h =>
    (range (2*j+1)).biUnion (pool V h)

theorem capture {t : Trial} (ok : Eligible E V j t) : t ∈ trials V j := by
  rcases t with ⟨R,h,A⟩
  obtain ⟨r,ne,u⟩ := ok
  have s : Sparse V j R h := invariant r
  obtain ⟨_,c,d⟩ := mem_filter.mp u
  obtain ⟨v,m,_,b,mark,out⟩ := support s c.anchor c.sub (fun x hx => R.min'_le x hx) d
  let U := higher V R (R.min' ne) ∪ A
  have pos : 0 < U.card := card_pos.mpr ⟨_,m⟩
  have size : U.card ≤ 2*j + 1 := b
  exact mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_of_le s.limit),
    mem_biUnion.mpr ⟨U.card-1,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨v,by omega⟩,
    mem_image.mpr ⟨_,mem_powerset.mpr mark,out⟩⟩⟩⟩

theorem markBound (size : U.card = k+1) : (marked V U h).card ≤ 2^k := by
  have ne : U.Nonempty := card_pos.mp (by omega)
  have hit : pivot U ∈ U := by rw [pivot,dif_pos ne]; exact U.min'_mem ne
  apply card_image_le.trans
  rw [card_powerset,card_erase_of_mem hit,size,Nat.add_sub_cancel]

theorem poolBound : (pool V h k).card ≤ V.card.choose (k+1) * 2^k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _U ∈ V.powersetCard (k+1), 2^k :=
      sum_le_sum fun _ u => markBound (mem_powersetCard.mp u).2
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard]

/-- The bound counts distinct trials. It does not charge for repeated visits
    to a state or for any work done within a single trial. -/
theorem trialBound {T : Finset Trial} (ok : ∀ t ∈ T, Eligible E V j t) :
    T.card ≤ (j+1) * ∑ k ∈ range (2*j+1), V.card.choose (k+1) * 2^k := by
  have sub : T ⊆ trials V j := fun t ht => capture (ok t ht)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _h ∈ range (j+1), ∑ k ∈ range (2*j+1), V.card.choose (k+1) * 2^k :=
      sum_le_sum fun _ _ => card_biUnion_le.trans (sum_le_sum fun _ _ => poolBound)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]

end
end IntervalCertificates.Acoustic.Capacity.Cut
