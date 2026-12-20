import IntervalCertificates.GroupSwitch

namespace IntervalCertificates.Acoustic.Capacity
open Finset

/-- A contact is a matched vertex adjacent to an exposed vertex.
    Strong contacts have at least two such neighbors. -/
def contact (E T : Edges) := (verts T).filter fun x => 0 < ((nbr E x) \ verts T).card

def strong (E T : Edges) := (verts T).filter fun x => 1 < ((nbr E x) \ verts T).card

variable {E T : Edges} {j x y u v z : ℕ} {p : ℕ → ℕ}

theorem strongSub (E T : Edges) : strong E T ⊆ contact E T := by
  intro w h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,by omega⟩

theorem contactSub (E T : Edges) : contact E T ⊆ verts T := filter_subset ..

theorem contactPair (h : x ∈ contact E T) :
    ∃ u, u ∉ verts T ∧ ({x,u} : Finset ℕ) ∈ E := by
  obtain ⟨u,hu⟩ := card_pos.mp (mem_filter.mp h).2
  exact ⟨u,(mem_sdiff.mp hu).2,inNbr.mp (mem_sdiff.mp hu).1⟩

theorem strongPair (h : x ∈ strong E T) :
    ∃ u v, u ≠ v ∧ u ∉ verts T ∧ v ∉ verts T ∧
      ({x,u} : Finset ℕ) ∈ E ∧ ({x,v} : Finset ℕ) ∈ E := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (mem_filter.mp h).2
  exact ⟨u,v,ne,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2,
    inNbr.mp (mem_sdiff.mp hu).1,inNbr.mp (mem_sdiff.mp hv).1⟩

theorem Best.external (o : Best E j T) (a : u ∉ verts T) :
    nbr E u ⊆ contact E T := by
  intro x hx
  have b := inNbr.mp hx
  have wh : x ∈ verts T := by
    by_contra c
    exact o.toNet.independent o.sub o.size o.cov a c b
  exact mem_filter.mpr ⟨wh,card_pos.mpr ⟨u,mem_sdiff.mpr ⟨inNbr.mpr (revEdge b),a⟩⟩⟩

theorem Best.lowDegree (o : Best E j T) (h : x ∈ strong E T)
    (e : ({x,y} : Finset ℕ) ∈ T) :
    2*deg E y ≤ (contact E T).card + (strong E T).card := by
  obtain ⟨a,b,ne,u,v,r,s⟩ := strongPair h
  have l := o.weight e u r
  have z := o.weight e v s
  have cn : nbr E a ∩ nbr E b ⊆ strong E T := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_inter.mp hw
    have on := contactSub E T (o.external u wa)
    refine mem_filter.mpr ⟨on,one_lt_card.mpr ⟨a,?_,b,?_,ne⟩⟩
    · exact mem_sdiff.mpr ⟨inNbr.mpr (revEdge (inNbr.mp wa)),u⟩
    exact mem_sdiff.mpr ⟨inNbr.mpr (revEdge (inNbr.mp wb)),v⟩
  have i := card_le_card cn
  have w := card_le_card (union_subset (o.external u) (o.external v))
  have q := card_union_add_card_inter (nbr E a) (nbr E b)
  unfold deg at *
  omega

/-- The mate of a strong contact has no exposed neighbors. -/
theorem Best.outside (o : Best E j T) (h : x ∈ strong E T)
    (e : ({x,y} : Finset ℕ) ∈ T) :
    nbr E y ⊆ verts T := by
  obtain ⟨a,b,ne,u,v,r,s⟩ := strongPair h
  intro w hw
  by_contra bad
  exact ne ((o.toNet.short o.sub o.size o.cov e u r bad (inNbr.mp hw)).trans
    (o.toNet.short o.sub o.size o.cov e v s bad (inNbr.mp hw)).symm)

theorem Best.disjointMates (o : Best E j T)
    (hp : ∀ x ∈ verts T, ({x,p x} : Finset ℕ) ∈ T) :
    Disjoint ((strong E T).image p) (contact E T) := by
  rw [disjoint_left]
  intro w hw hit
  obtain ⟨a,h,rfl⟩ := mem_image.mp hw
  obtain ⟨u,b,c⟩ := contactPair hit
  exact b (o.outside h (hp a (mem_filter.mp h).1) (inNbr.mpr c))

/-- The mate of a strong contact avoids every contact's mate. -/
theorem Best.highDegree (o : Best E j T)
    (hp : ∀ x ∈ verts T, ({x,p x} : Finset ℕ) ∈ T)
    (inj : Set.InjOn p ↑(verts T)) (h : x ∈ strong E T) :
    deg E (p x) + (contact E T).card ≤ 2*j := by
  have e := hp x (mem_filter.mp h).1
  have inside : (contact E T).image p ⊆ verts T := by
    intro w hw
    obtain ⟨a,h,rfl⟩ := mem_image.mp hw
    exact (nodes (hp a (contactSub E T h))).2
  have dis : Disjoint (nbr E (p x)) ((contact E T).image p) := by
    rw [disjoint_left]
    intro w hw hit
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
    obtain ⟨v,c,d⟩ := contactPair hz
    obtain ⟨a,b,ne,u,l,r,s⟩ := strongPair h
    have f := hp z (contactSub E T hz)
    by_cases eq : a = v
    · exact o.long e f l s c d (by omega) (inNbr.mp hw)
    exact o.long e f u r c d eq (inNbr.mp hw)
  have q := card_le_card (union_subset (o.outside h e) inside)
  rw [card_union_of_disjoint dis,card_image_of_injOn (inj.mono (contactSub E T)),o.cov] at q
  exact q

theorem Best.strongSize (o : Best E j T)
    (hp : ∀ x ∈ verts T, ({x,p x} : Finset ℕ) ∈ T)
    (inj : Set.InjOn p ↑(verts T)) :
    (strong E T).card + (contact E T).card ≤ 2*j := by
  have f : strong E T ⊆ verts T := filter_subset ..
  have sub : (strong E T).image p ⊆ verts T := by
    intro w hw
    obtain ⟨a,h,rfl⟩ := mem_image.mp hw
    exact (nodes (hp a (f h))).2
  have bd := card_le_card (union_subset sub (contactSub E T))
  rw [card_union_of_disjoint (o.disjointMates hp),card_image_of_injOn (inj.mono f),o.cov] at bd
  exact bd

end IntervalCertificates.Acoustic.Capacity
