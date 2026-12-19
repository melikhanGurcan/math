import IntervalCertificates.HiddenCoverage

namespace IntervalCertificates.Acoustic.Hidden
open Finset
noncomputable section
variable {I L : Type} [DecidableEq L]

/-- At each receiver the complete occupied set must contain the
    displayed labels. Only labels in the specified pool can be hidden. -/
structure Report (L : Type) where
  shown : Bool → Finset L
  pool : Bool → Finset L
  budget : Bool → ℕ

namespace Report
variable (d : Report L)
def required := d.shown false ∪ d.shown true

def Accept (y : Bool) (u : Finset L) :=
  d.shown y ⊆ u ∧ u \ d.shown y ⊆ d.pool y ∧ (u \ d.shown y).card ≤ d.budget y

def Fits (u : Finset L) := ∀ y, d.Accept y u

theorem contains {u : Finset L} (h : d.Fits u) : d.required ⊆ u :=
  union_subset (h false).1 (h true).1

theorem shownSub (y : Bool) : d.shown y ⊆ d.required := by
  cases y
  · exact subset_union_left ..
  · exact subset_union_right ..

theorem shrink {u v : Finset L} (h : d.Fits u) (a : d.required ⊆ v) (b : v ⊆ u) :
    d.Fits v := by
  intro y
  have incl : v \ d.shown y ⊆ u \ d.shown y := by
    intro x hx
    obtain ⟨e,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨b e,n⟩
  exact ⟨(d.shownSub y).trans a,incl.trans (h y).2.1,(card_le_card incl).trans (h y).2.2⟩

def left (y : Bool) := d.budget y - (d.required \ d.shown y).card
def spare := min (d.left false) (d.left true)
def common := (d.pool false ∩ d.pool true) \ d.required

/-- Every mandatory label missing on the other side consumes one
    allowance there. Only a common unknown set remains to be chosen. -/
theorem reduce (u : Finset L) :
    d.Fits u ↔ d.Fits d.required ∧ d.required ⊆ u ∧
      u \ d.required ⊆ d.common ∧ (u \ d.required).card ≤ d.spare := by
  constructor
  · intro h
    have sub := d.contains h
    refine ⟨d.shrink h Subset.rfl sub,sub,?_,?_⟩
    · intro x hx
      obtain ⟨e,n⟩ := mem_sdiff.mp hx
      have ok (y : Bool) : x ∈ d.pool y :=
        (h y).2.1 (mem_sdiff.mpr ⟨e,fun l => n (d.shownSub y l)⟩)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨ok _,ok _⟩,n⟩
    have cost (y : Bool) : (u \ d.required).card ≤ d.left y := by
      have a := (h y).2.2
      have t := card_le_card (d.shownSub y)
      unfold left
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset (d.shownSub y)]
      rw [card_sdiff_of_subset ((d.shownSub y).trans sub)] at a
      omega
    exact le_min (cost _) (cost _)
  rintro ⟨h,sub,ext,b⟩ y
  refine ⟨(d.shownSub y).trans sub,?_,?_⟩
  · intro x hx
    obtain ⟨e,n⟩ := mem_sdiff.mp hx
    by_cases t : x ∈ d.required
    · exact (h y).2.1 (mem_sdiff.mpr ⟨t,n⟩)
    have j := mem_inter.mp (mem_sdiff.mp (ext (mem_sdiff.mpr ⟨e,t⟩))).1
    cases y
    · exact j.1
    · exact j.2
  have small : d.spare ≤ d.left y := by
    cases y
    · exact min_le_left ..
    · exact min_le_right ..
  have c := b.trans small
  have a := (h y).2.2
  have t := card_le_card sub
  unfold left at c
  rw [card_sdiff_of_subset sub] at c
  rw [card_sdiff_of_subset (d.shownSub y)] at a c
  rw [card_sdiff_of_subset ((d.shownSub y).trans sub)]
  omega

variable [DecidableEq I]
def Works (a : Finset I) (f : I → Finset L) (q : ℕ) :=
  ∃ s ⊆ a, s.card = q ∧ d.Fits (s.biUnion f)

def Live (a : Finset I) (f : I → Finset L) (u : Finset L) :=
  d.Fits u ∧ d.required ⊆ (allowed a f u).biUnion f

def floor (a : Finset I) (f : I → Finset L) :=
  d.required.card - (pack a f d.required).card

variable {a : Finset I} {f : I → Finset L}

theorem disjunction (small : ∀ i ∈ a, (f i).card ≤ 2) (q : ℕ) :
    d.Works a f q ↔ d.floor a f ≤ q ∧
      ∃ u, d.Live a f u ∧ q ≤ (allowed a f u).card := by
  constructor
  · rintro ⟨s,hs,rfl,c⟩
    have t := d.contains c
    obtain ⟨x,y,z⟩ := (covering small t s.card).mp ⟨s,hs,rfl,t,Subset.rfl⟩
    exact ⟨y,_,⟨c,x⟩,z⟩
  rintro ⟨y,u,⟨c,x⟩,z⟩
  obtain ⟨s,hs,hq,r,b⟩ := (covering small (d.contains c) q).mpr ⟨x,y,z⟩
  exact ⟨s,hs,hq,d.shrink c r b⟩

/-- All viable placements share the same lower endpoint. -/
theorem interval (small : ∀ i ∈ a, (f i).card ≤ 2) {k q : ℕ}
    (ok : d.Works a f q) (lo : d.floor a f ≤ k) (hi : k ≤ q) : d.Works a f k := by
  obtain ⟨_,u,h,t⟩ := (d.disjunction small q).mp ok
  exact (d.disjunction small k).mpr ⟨lo,u,h,hi.trans t⟩

omit [DecidableEq I] in
theorem viable {u : Finset L} (h : d.Live a f u) :
    d.Works a f (allowed a f u).card :=
  ⟨_,filter_subset ..,rfl,d.shrink h.1 h.2 (allowedSub.mp Subset.rfl).2⟩

/-- There is a single optimal placement certifying every count in
    the group. The label type itself need not be finite. -/
theorem best (small : ∀ i ∈ a, (f i).card ≤ 2) {q : ℕ} (ok : d.Works a f q) :
    ∃ u, d.Live a f u ∧ ∀ k,
      d.Works a f k ↔ d.floor a f ≤ k ∧ k ≤ (allowed a f u).card := by
  classical
  let b := a.powerset.filter fun s => d.Fits (s.biUnion f)
  obtain ⟨s,hs,_,c⟩ := ok
  have ne : b.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,c⟩⟩
  obtain ⟨t,ht,m⟩ := exists_max_image b Finset.card ne
  obtain ⟨p,h⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp p
  have incl : t ⊆ allowed a f (t.biUnion f) := allowedSub.mpr ⟨sub,Subset.rfl⟩
  have live : d.Live a f (t.biUnion f) := by
    refine ⟨h,?_⟩
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp (d.contains h hx)
    exact mem_biUnion.mpr ⟨i,incl hi,e⟩
  refine ⟨_,live,fun k => ⟨fun w => ⟨((d.disjunction small k).mp w).1,?_⟩,
    fun x => d.interval small (d.viable live) x.1 x.2⟩⟩
  obtain ⟨v,hv,rfl,e⟩ := w
  exact (m v (mem_filter.mpr ⟨mem_powerset.mpr hv,e⟩)).trans (card_le_card incl)

end Report
end
end IntervalCertificates.Acoustic.Hidden
