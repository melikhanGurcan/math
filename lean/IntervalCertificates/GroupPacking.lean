import IntervalCertificates.GroupSchedule

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

abbrev Edges := Finset (Finset ℕ)

def verts (E : Edges) := E.biUnion id

def nbr (E : Edges) (x : ℕ) := (verts E).filter fun y => ({x,y} : Finset ℕ) ∈ E

def deg (E : Edges) (x : ℕ) := (nbr E x).card

structure Net (E : Edges) (j : ℕ) : Prop where
  two : ∀ e ∈ E, e.card = 2
  big : ∀ R ⊆ E, (verts R).card ≤ R.card+j
  has : ∃ R ⊆ E, R.card = j ∧ (verts R).card = 2*j

structure Best (E : Edges) (j : ℕ) (T : Edges) : Prop extends Net E j where
  sub : T ⊆ E
  size : T.card = j
  cov : (verts T).card = 2*j
  least : ∀ R ⊆ E, R.card = j → (verts R).card = 2*j →
    (∑ x ∈ verts T, deg E x) ≤ ∑ x ∈ verts R, deg E x

variable {E T : Edges} {j n x y u v : ℕ}

theorem network {a : Group} (h : Graph n a) :
    ∃ E : Edges, E.card = a.m ∧ (verts E).card = a.v ∧ Net E a.ν := by
  obtain ⟨f,T,sz,uniq,_,vc,p,c⟩ := h
  let A := range a.m
  have inj : Set.InjOn f ↑A := fun i hi l hl eq =>
    uniq i (mem_range.mp hi) l (mem_range.mp hl) eq
  have union (L : Finset ℕ) : verts (L.image f) = L.biUnion f := by
    ext x; simp [verts,mem_biUnion]
  refine ⟨A.image f,(card_image_of_injOn inj).trans (card_range _),
    (congrArg Finset.card (union A)).trans vc,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact sz i (mem_range.mp hi)
  · intro R hr
    let L := A.filter fun i => f i ∈ R
    have sub : L ⊆ A := filter_subset _ _
    have eq : L.image f = R := by
      ext e
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hr h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
    obtain ⟨U,hu,pack,bd⟩ := extractPacking f L
      (fun i hi => (sz i (mem_range.mp (sub hi))).le)
    have gg := p.2.2 U (hu.trans sub) pack
    rw [← eq,union,card_image_of_injOn (inj.mono sub)]
    omega
  · refine ⟨T.image f,image_subset_image p.1,(card_image_of_injOn (inj.mono p.1)).trans c,?_⟩
    rw [union,p.2.1,c]

theorem Net.best (o : Net E j) : ∃ T, Best E j T := by
  let s := E.powerset.filter fun t => t.card = j ∧ (verts t).card = 2*j
  obtain ⟨R,r,p⟩ := o.has
  have ne : s.Nonempty := ⟨R,mem_filter.mpr ⟨mem_powerset.mpr r,p⟩⟩
  obtain ⟨T,h,l⟩ := exists_min_image s (fun t => ∑ x ∈ verts t, deg E x) ne
  obtain ⟨sub,c,v⟩ := mem_filter.mp h
  exact ⟨T,o,mem_powerset.mp sub,c,v,fun t e a b =>
    l t (mem_filter.mpr ⟨mem_powerset.mpr e,a,b⟩)⟩

theorem nodes (h : ({x,y} : Finset ℕ) ∈ E) : x ∈ verts E ∧ y ∈ verts E :=
  ⟨mem_biUnion.mpr ⟨_,h,mem_insert_self ..⟩,
   mem_biUnion.mpr ⟨_,h,mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem inNbr : y ∈ nbr E x ↔ ({x,y} : Finset ℕ) ∈ E :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(nodes h).2,h⟩⟩

theorem Net.adj (o : Net E j) (h : x ∈ verts E) :
    ∃ y, ({x,y} : Finset ℕ) ∈ E := by
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
  obtain ⟨i,l,_,rfl⟩ := card_eq_two.mp (o.two _ he)
  simp only [id_eq,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨l,he⟩
  exact ⟨i,by rwa [pair_comm]⟩

theorem Net.ne (o : Net E j) (h : ({x,y} : Finset ℕ) ∈ E) : x ≠ y := by
  intro eq
  have := o.two _ h
  simp [eq] at this

theorem Net.erase (o : Net E j) (ht : T ⊆ E) (sz : T.card = j)
    (cv : (verts T).card = 2*j) (h : ({x,y} : Finset ℕ) ∈ T) :
    x ∉ verts (T.erase {x,y}) ∧ y ∉ verts (T.erase {x,y}) := by
  let L := T.erase {x,y}
  have ub := twoSlots id L (fun i hi => (o.two _ (ht (mem_of_mem_erase hi))).le)
  change (verts L).card ≤ 2*L.card at ub
  have v : verts T = insert x (insert y (verts L)) := by
    calc
      _ = verts (insert {x,y} L) := by rw [show insert {x,y} L = T from insert_erase h]
      _ = _ := by simp [verts]
  have w : L.card = j-1 := (card_erase_of_mem h).trans (by rw [sz])
  have g := card_pos.mpr (show T.Nonempty from ⟨_,h⟩)
  rw [v] at cv
  have cx := card_insert_le x (insert y (verts L))
  have cy := card_insert_le y (verts L)
  constructor
  · intro a
    rw [insert_eq_of_mem (mem_insert_of_mem (show x ∈ verts L from a))] at cv
    omega
  intro a
  rw [insert_eq_of_mem (show y ∈ verts L from a)] at cv cx
  omega

theorem Best.partner (o : Best E j T) :
    ∃ p : ℕ → ℕ, (∀ x ∈ verts T, ({x,p x} : Finset ℕ) ∈ T) ∧
      Set.InjOn p ↑(verts T) := by
  have hit (i : ℕ) : ∃ l, i ∈ verts T → ({i,l} : Finset ℕ) ∈ T := by
    by_cases h : i ∈ verts T
    · obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
      obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (o.two _ (o.sub he))
      simp only [id_eq,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ⟨b,fun _ => he⟩
      exact ⟨a,fun _ => by rwa [pair_comm]⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  choose p hp using hit
  refine ⟨p,hp,?_⟩
  intro a ha b hb e
  have h := hp b hb
  rw [← e] at h
  by_contra ne
  have f : ({b,p a} : Finset ℕ) ≠ {a,p a} := by
    intro eq
    have l : b ∈ ({a,p a} : Finset ℕ) := eq ▸ mem_insert_self ..
    simp only [mem_insert,mem_singleton] at l
    exact (o.toNet.ne (o.sub h)) (l.resolve_left (Ne.symm ne))
  exact (o.toNet.erase o.sub o.size o.cov (hp a ha)).2 (nodes (mem_erase.mpr ⟨f,h⟩)).2

end IntervalCertificates.Acoustic.Capacity
