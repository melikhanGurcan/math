import IntervalCertificates.GroupPacking

namespace IntervalCertificates.Acoustic.Capacity
open Finset
variable {E T : Edges} {j x y u v p q : ℕ}

theorem revEdge (h : ({x,y} : Finset ℕ) ∈ E) : ({y,x} : Finset ℕ) ∈ E := by
  rwa [pair_comm]

theorem Net.independent (o : Net E j) (ts : T ⊆ E) (sz : T.card = j)
    (cv : (verts T).card = 2*j) (a : x ∉ verts T) (b : y ∉ verts T)
    (e : ({x,y} : Finset ℕ) ∈ E) : False := by
  have ne := o.ne e
  have h := o.big _ (insert_subset e ts)
  have z := card_insert_le ({x,y} : Finset ℕ) T
  have eq : verts (insert {x,y} T) = insert x (insert y (verts T)) := by simp [verts]
  rw [eq,card_insert_of_notMem (by simp [ne,a]),card_insert_of_notMem b] at h
  omega

def swap (T : Edges) (x p u : ℕ) : Edges :=
  insert {x,u} (T.erase {x,p})

theorem Net.exchange (o : Net E j) (ts : T ⊆ E) (sz : T.card = j)
    (cv : (verts T).card = 2*j) (e : ({x,p} : Finset ℕ) ∈ T)
    (a : u ∉ verts T) (b : ({x,u} : Finset ℕ) ∈ E) :
    swap T x p u ⊆ E ∧ (swap T x p u).card = j ∧
    (verts (swap T x p u)).card = 2*j ∧
    verts (swap T x p u) = insert u ((verts T).erase p) := by
  have pp := (nodes e).2
  have t0 := card_pos.mpr (show T.Nonempty from ⟨_,e⟩)
  have ne : x ≠ p := o.ne (ts e)
  have no : ({x,u} : Finset ℕ) ∉ T.erase {x,p} :=
    fun h => a (nodes (mem_of_mem_erase h)).2
  have v : verts T = insert x (insert p (verts (T.erase {x,p}))) := by
    calc
      _ = verts (insert {x,p} (T.erase {x,p})) := by rw [insert_erase e]
      _ = _ := by simp [verts]
  have k := (o.erase ts sz cv e).2
  have eq : verts (swap T x p u) = insert u ((verts T).erase p) := by
    have lhs : verts (swap T x p u) = insert x (insert u (verts (T.erase {x,p}))) :=
      by simp [swap,verts]
    rw [lhs,v,erase_insert_of_ne ne,erase_insert k,insert_comm]
  refine ⟨insert_subset b ((erase_subset ..).trans ts),?_,?_,eq⟩
  · rw [swap,card_insert_of_notMem no,card_erase_of_mem e]
    omega
  rw [eq,card_insert_of_notMem (fun l => a (mem_of_mem_erase l)),card_erase_of_mem pp,cv]
  omega

theorem Best.weight (o : Best E j T) (e : ({x,p} : Finset ℕ) ∈ T)
    (a : u ∉ verts T) (b : ({x,u} : Finset ℕ) ∈ E) : deg E p ≤ deg E u := by
  obtain ⟨h,s,t,c⟩ := o.toNet.exchange o.sub o.size o.cov e a b
  have l := o.least _ h s t
  rw [c,sum_insert (fun l => a (mem_of_mem_erase l))] at l
  have := add_sum_erase (verts T) (deg E) (nodes e).2
  omega

/-- Two external vertices cannot extend opposite ends of one pair. -/
theorem Net.short (o : Net E j) (ts : T ⊆ E) (sz : T.card = j)
    (cv : (verts T).card = 2*j) (e : ({x,p} : Finset ℕ) ∈ T)
    (a : u ∉ verts T) (b : ({x,u} : Finset ℕ) ∈ E)
    (c : v ∉ verts T) (d : ({p,v} : Finset ℕ) ∈ E) : u = v := by
  by_contra h
  obtain ⟨sub,s,t,w⟩ := o.exchange ts sz cv e a b
  have pn : p ≠ u := fun l => a (l ▸ (nodes e).2)
  exact o.independent sub s t (by rw [w];simp [pn])
    (by rw [w];simp [Ne.symm h,c]) d

/-- The augmenting path of length five is excluded by switching
    one pair and applying the previous length-three statement. -/
theorem Best.long (o : Best E j T) (e : ({x,p} : Finset ℕ) ∈ T)
    (f : ({y,q} : Finset ℕ) ∈ T)
    (a : u ∉ verts T) (b : ({x,u} : Finset ℕ) ∈ E)
    (c : v ∉ verts T) (d : ({y,v} : Finset ℕ) ∈ E)
    (ne : u ≠ v) (l : ({p,q} : Finset ℕ) ∈ E) : False := by
  obtain ⟨sub,s,t,w⟩ := o.toNet.exchange o.sub o.size o.cov e a b
  have pn : p ≠ u := fun z => a (z ▸ (nodes e).2)
  have diff : ({y,q} : Finset ℕ) ≠ {x,p} := by
    intro eq
    have h : p ∈ ({y,q} : Finset ℕ) := eq.symm ▸ mem_insert_of_mem (mem_singleton_self p)
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h
    · rw [← h] at d
      exact ne (o.toNet.short o.sub o.size o.cov e a b c d)
    exact o.toNet.ne l h
  have g : ({y,q} : Finset ℕ) ∈ swap T x p u :=
    mem_insert_of_mem (mem_erase.mpr ⟨diff,f⟩)
  have h := o.toNet.short sub s t g (by rw [w];simp [ne.symm,c]) d
    (by rw [w];simp [pn]) (revEdge l)
  exact c (h.symm ▸ (nodes e).2)

end IntervalCertificates.Acoustic.Capacity
