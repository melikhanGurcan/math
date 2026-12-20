import IntervalCertificates.GroupBergeBarrier

/- Largest interval of independent edge choices on which the matching
   number stays fixed. The upper and lower endpoint optimizations separate.
   The strict profile stores the largest edge count plus one. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H L U Z M : Edges} {k : ℕ}

structure Stable (E H Z L U : Edges) : Prop where
  low : E ⊆ L
  left : L ⊆ H
  right : H ⊆ U
  high : U ⊆ Z
  start : rank L = rank H
  stop : rank U = rank H

def overlap (E H : Edges) :=
  (H.powerset.filter (Top H)).sup fun T => (T ∩ E).card

def dimension (E H Z : Edges) :=
  (H.powerset ×ˢ Z.powerset).filter (fun p => Stable E H Z p.1 p.2)
    |>.sup fun p => (p.2 \ p.1).card

/-- One packed lower witness and one upper partition certify every
    intermediate graph. Conversely, a constant interval admits this pair. -/
theorem commonCertificate (sim : Simple V U) (sub : L ⊆ U) :
    (∀ G, L ⊆ G → G ⊆ U → rank G = k) ↔
    ∃ T R P, T ⊆ L ∧ Packed id T ∧ T.card = k ∧ R ⊆ V ∧
      Valid U R P ∧ (V \ R).card + cost P = k := by
  constructor
  · intro h
    obtain ⟨T,t⟩ := topExists L
    obtain ⟨_,R,P,a,r,v,c⟩ := attained sim
    exact ⟨T,R,P,t.sub,packed t,t.size.trans (h L (Subset.refl L) sub),r,v,
      c.trans (a.size.trans (h U sub (Subset.refl U)))⟩
  · rintro ⟨T,R,P,t,p,w,_,v,c⟩ G gl gu
    have bound : rank (saturate U R P) ≤ (V \ R).card + cost P :=
      matchingCap sim (Subset.refl U) v
    have lower := upper (t.trans gl) p
    have higher := (rankMono (gu.trans (saturation (Subset.refl U) v).1)).trans bound
    omega

theorem allStable (s : Stable E H Z L U) (G : Edges) (l : L ⊆ G) (u : G ⊆ U) :
    rank G = rank H :=
  le_antisymm ((rankMono u).trans s.stop.le) (s.start.ge.trans (rankMono l))

theorem overlapBest (E H : Edges) :
    ∃ T, Top H T ∧ (T ∩ E).card = overlap E H := by
  obtain ⟨M,a⟩ := topExists H
  have ne : (H.powerset.filter (Top H)).Nonempty :=
    ⟨M,mem_filter.mpr ⟨mem_powerset.mpr a.sub,a⟩⟩
  obtain ⟨T,t,v⟩ := exists_mem_eq_sup _ ne fun T => (T ∩ E).card
  exact ⟨T,(mem_filter.mp t).2,v.symm⟩

theorem lowerEndpoint (low : E ⊆ H) :
    ∃ L, E ⊆ L ∧ L ⊆ H ∧ rank L = rank H ∧ L.card + overlap E H = E.card + rank H := by
  obtain ⟨T,t,o⟩ := overlapBest E H
  have sub := union_subset t.sub low
  have lower := upper (H:=T ∪ E) subset_union_left (packed t)
  have higher := rankMono sub
  have bound := card_union_add_card_inter T E
  have eq := t.size
  exact ⟨T ∪ E,subset_union_right,sub,by omega,by omega⟩

theorem lowerBound (low : E ⊆ L) (left : L ⊆ H) (eq : rank L = rank H) :
    E.card + rank H ≤ L.card + overlap E H := by
  obtain ⟨T,t⟩ := topExists L
  have a : Top H T := ⟨t.sub.trans left,t.size.trans eq,by rw [t.cov,eq]⟩
  have b : (T ∩ E).card ≤ overlap E H :=
    Finset.le_sup (f:=fun S => (S ∩ E).card) (mem_filter.mpr ⟨mem_powerset.mpr a.sub,a⟩)
  have c := card_le_card (union_subset t.sub low)
  have d := card_union_add_card_inter T E
  have e := a.size
  omega

theorem upperBound (sim : Simple V Z) (right : H ⊆ U) (high : U ⊆ Z) (eq : rank U = rank H) :
    U.card < separatorCap V H Z (rank H + 1) :=
  (exactProfile sim (right.trans high)).mpr ⟨U,high,right,by omega,le_rfl⟩

theorem upperEndpoint (sim : Simple V Z) (high : H ⊆ Z) :
    ∃ U, H ⊆ U ∧ U ⊆ Z ∧ rank U = rank H ∧ U.card + 1 = separatorCap V H Z (rank H + 1) := by
  have base := upperBound sim (Subset.refl H) high rfl
  have near : separatorCap V H Z (rank H + 1) - 1 < separatorCap V H Z (rank H + 1) := by omega
  obtain ⟨U,u,r,q,n⟩ := (exactProfile sim high).mp near
  have up := rankMono r
  have eq : rank U = rank H := by omega
  have b := upperBound sim r u eq
  exact ⟨U,r,u,eq,by omega⟩

theorem intervalBound (sim : Simple V Z) (s : Stable E H Z L U) :
    (U \ L).card + E.card + rank H + 1 ≤ separatorCap V H Z (rank H + 1) + overlap E H := by
  have lower := lowerBound s.low s.left s.start
  have higher := upperBound sim s.right s.high s.stop
  have sub := s.left.trans s.right
  have le := card_le_card sub
  rw [card_sdiff_of_subset sub]
  omega

theorem optimalInterval (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) :
    ∃ L U, Stable E H Z L U ∧
      (U \ L).card + E.card + rank H + 1 = separatorCap V H Z (rank H + 1) + overlap E H := by
  obtain ⟨L,l,a,b,c⟩ := lowerEndpoint low
  obtain ⟨U,r,u,p,q⟩ := upperEndpoint sim high
  have sub := a.trans r
  have le := card_le_card sub
  refine ⟨L,U,⟨l,a,r,u,b,p⟩,?_⟩
  rw [card_sdiff_of_subset sub]
  omega

theorem dimensionEq (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) :
    dimension E H Z + E.card + rank H + 1 = separatorCap V H Z (rank H + 1) + overlap E H := by
  obtain ⟨L,U,s,t⟩ := optimalInterval sim low high
  let choices := (H.powerset ×ˢ Z.powerset).filter (fun p => Stable E H Z p.1 p.2)
  have mem : (L,U) ∈ choices :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr s.left,mem_powerset.mpr s.high⟩,s⟩
  have below : (U \ L).card ≤ dimension E H Z :=
    Finset.le_sup (f:=fun p => (p.2 \ p.1).card) mem
  obtain ⟨p,m,e⟩ := exists_mem_eq_sup choices ⟨_,mem⟩ (fun p => (p.2 \ p.1).card)
  have above := intervalBound sim (mem_filter.mp m).2
  change dimension E H Z = _ at e
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
