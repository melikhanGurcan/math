import IntervalCertificates.GroupEdgeCount
import IntervalCertificates.GroupSwitch
import IntervalCertificates.GroupChord

namespace IntervalCertificates.Acoustic.Capacity
open Finset

/-- When each matched vertex meets at most one exposed vertex,
pick two exposed vertices and charge the degrees of two partners. -/
theorem noHeavy {E T : Edges} {j n : ℕ} (o : Best E j T) (hn : (verts E).card ≤ n)
    (big : 2*j+2 ≤ (verts E).card)
    (thin : ∀ x ∈ verts T, ((nbr E x) \ verts T).card ≤ 1) :
    E.card ≤ n-1 + pairs (2*j-1) := by
  have sub : verts T ⊆ verts E := biUnion_subset_biUnion_of_subset_left id o.sub
  have two : 1 < (verts E \ verts T).card := by
    rw [card_sdiff_of_subset sub,o.cov]
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
  obtain ⟨a,b⟩ := mem_sdiff.mp hu
  obtain ⟨c,d⟩ := mem_sdiff.mp hv
  have ind {i l : ℕ} (f : i ∉ verts T) (z : ({i,l} : Finset ℕ) ∈ E) : l ∈ verts T := by
    by_contra g
    exact o.toNet.independent o.sub o.size o.cov f g z
  have dis : Disjoint (nbr E u) (nbr E v) := by
    rw [disjoint_left]
    intro w hw gw
    have r := revEdge (inNbr.mp hw)
    have l := revEdge (inNbr.mp gw)
    have s : ({u,v} : Finset ℕ) ⊆ nbr E w \ verts T :=
      insert_subset (mem_sdiff.mpr ⟨inNbr.mpr r,b⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨inNbr.mpr l,d⟩))
    have z := (card_le_card s).trans (thin w (ind b (inNbr.mp hw)))
    rw [card_pair ne] at z
    omega
  have z : nbr E u ∪ nbr E v ⊆ verts T := by
    intro w m
    rcases mem_union.mp m with e|e
    · exact ind b (inNbr.mp e)
    · exact ind d (inNbr.mp e)
  have sum := card_le_card z
  rw [card_union_of_disjoint dis,o.cov] at sum
  change deg E u + deg E v ≤ 2*j at sum
  obtain ⟨x,ux⟩ := o.toNet.adj a
  obtain ⟨y,vy⟩ := o.toNet.adj c
  have xx := ind b ux
  have yy := ind d vy
  have xy : x ≠ y := fun eq =>
    disjoint_left.mp dis (inNbr.mpr ux) (eq.symm ▸ inNbr.mpr vy)
  obtain ⟨p,edge,inj⟩ := o.partner
  have pn : p x ≠ p y := fun h => xy (inj xx yy h)
  have pw : ({p x,p y} : Finset ℕ) ⊆ verts T :=
    insert_subset (nodes (edge x xx)).2 (singleton_subset_iff.mpr (nodes (edge y yy)).2)
  have w : deg E (p x) + deg E (p y) ≤ 2*j :=
    (Nat.add_le_add (o.weight (edge x xx) b (revEdge ux))
      (o.weight (edge y yy) d (revEdge vy))).trans sum
  have charge := edgeCost o.toNet (verts T) _ pw sub
    (fun i hi l hl h => (mem_sdiff.mp hl).2 (ind (mem_sdiff.mp hi).2 h))
  have rem : (∑ w ∈ verts T \ {p x,p y}, ((nbr E w) \ verts T).card) ≤ 2*j-2 := by
    refine (sum_le_sum (fun i m => thin i (mem_sdiff.mp m).1)).trans ?_
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset pw,card_pair pn,o.cov]
  rw [o.cov,card_pair pn,sum_insert (by simp [pn]),sum_singleton] at charge
  have low := card_le_card pw
  rw [card_pair pn,o.cov] at low
  exact le_trans (charge.trans (Nat.add_le_add (Nat.add_le_add_left w _) rem))
    (noHigh (by omega) (by omega))

end IntervalCertificates.Acoustic.Capacity
