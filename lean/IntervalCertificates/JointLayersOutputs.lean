import IntervalCertificates.JointLayers

/- The output quotient has its own indices. A selector points from each
   output to a terminal row. A second map covers every row passing the
   cap. Neither map is assumed injective. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers
open FiniteMasks

def pick (w b p : ℕ) (t : Table) (i : ℕ) : Key := emit w t (column b p i)

def values (w b n p : ℕ) (t : Table) : List Key :=
  (List.range n).map (pick w b p t)

def valid (k w b p : ℕ) (t : Table) (i : ℕ) : Bool :=
  decide (column b p i < t.n) && decide ((pick w b p t i).2 < 2^(k+1))

def covered (k w b n p q : ℕ) (t : Table) (i : ℕ) : Bool :=
  let j := column b q i
  decide (2^(k+1) ≤ (emit w t i).2) ||
    (decide (j < n) && (pick w b p t j == emit w t i))

variable {k w b n p q : ℕ} {t : Table} {u : Key}

theorem output_spec (exactRows : correct w (3*k) 2 t)
    (pos : atAll n (valid k w b p t) = true)
    (all : atAll t.n (covered k w b n p q t) = true) :
    u ∈ values w b n p t ↔
      capped k (readKey u) ∧ accepts true (3*k) (readKey u).1 (readKey u).2 := by
  rw [values,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have good := all_ok _ _ pos j (List.mem_range.mp hj)
    obtain ⟨i,bound⟩ := (Bool.and_eq_true ..).mp good
    obtain ⟨x,hx,hg⟩ := exactRows.2 (column b p j) (of_decide_eq_true i)
    exact ⟨Small.cap_iff.mpr (of_decide_eq_true bound),x,hx,same hg (output_iff.mp rfl)⟩
  rintro ⟨cap,x,hx,ho⟩
  have lim : bound 2 x (3*k) := by
    intro i hi use c h
    have := cap c ((ho.2 c).mpr ⟨i,hi,use,h⟩)
    omega
  obtain ⟨i,hi,hg⟩ := exactRows.1 x hx lim
  have eq : emit w t i = u :=
    read_inj (output_iff.mpr (same (fun j hj => (hg j hj).symm) ho))
  have row := all_ok _ _ all i hi
  unfold covered at row
  dsimp only at row
  rw [eq,Bool.or_eq_true] at row
  have small := Small.cap_iff.mp cap
  obtain ⟨l,e⟩ := (Bool.and_eq_true ..).mp (row.resolve_left
    (fun h => small.not_ge (of_decide_eq_true h)))
  exact ⟨_,List.mem_range.mpr (of_decide_eq_true l),eq_of_beq e⟩

theorem keys_eq (exactRows : correct w (3*k) 2 t)
    (pos : atAll n (valid k w b p t) = true)
    (all : atAll t.n (covered k w b n p q t) = true) :
    keys k = (values w b n p t).toFinset := by
  apply Finset.ext
  intro v
  rw [List.mem_toFinset,output_spec exactRows pos all,← key_iff]
  constructor
  · exact fun h => ⟨v,h,rfl⟩
  rintro ⟨u,h,e⟩
  exact read_inj e ▸ h

theorem count (exactRows : correct w (3*k) 2 t)
    (pos : atAll n (valid k w b p t) = true)
    (all : atAll t.n (covered k w b n p q t) = true)
    (uniq : (values w b n p t).Nodup) :
    (keys k).card = n := by
  rw [keys_eq exactRows pos all,List.toFinset_card_of_nodup uniq,values,
    List.length_map,List.length_range]

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers
