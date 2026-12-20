import IntervalCertificates.GroupBergeWeighted

/- A second interval property: keeping the entire set of source counts.
   The edge-count and matching tests at opposite endpoints need not agree. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section

variable {H L U : Edges} {N s D F q : ℕ}

def Same (N s D F : ℕ) (L U : Edges) :=
  ∀ i, Fits N s D F (profile L) i ↔ Fits N s D F (profile U) i

def firstCount (N F : ℕ) (H : Edges) :=
  max ((N-F+1)/2) (N-F-(profile H).ν)

theorem countsBetween (l : L ⊆ H) (u : H ⊆ U) (eq : Same N s D F L U) :
    Same N s D F L H ∧ Same N s D F H U :=
  ⟨fun i => ⟨retain l le_rfl,fun a => (eq i).mpr (retain u le_rfl a)⟩,
   fun i => ⟨retain u le_rfl,fun a => retain l le_rfl ((eq i).mpr a)⟩⟩

theorem rigidCounts (l : L ⊆ H) (u : H ⊆ U) (hit : Fits N s D F (profile H) q)
    (below : H.card + D < s) (eq : Same N s D F L U) : L = H ∧ H = U := by
  obtain ⟨a,b⟩ := countsBetween l u eq
  obtain ⟨floor,cap,edge,quota,matchSize⟩ := Mask.hit.mp hit
  have right : Fits N s D F (profile H) (H.card + D) :=
    Mask.hit.mpr ⟨by omega,by omega,by omega,quota,by omega⟩
  have left := (Mask.hit.mp ((a _).mpr right)).2.2.1
  refine ⟨eq_of_subset_of_card_le l (by omega),eq_of_subset_of_card_le u ?_⟩
  by_contra longer
  obtain ⟨_,_,_,extra,more⟩ := Mask.hit.mp (retain u le_rfl right)
  have new : Fits N s D F (profile U) (H.card + D + 1) :=
    Mask.hit.mpr ⟨by omega,by omega,by omega,extra,by omega⟩
  have bad := (Mask.hit.mp ((b _).mpr new)).2.2.1
  omega

theorem firstFits (hit : Fits N s D F (profile H) s) :
    Fits N s D F (profile H) (firstCount N F H) := by
  obtain ⟨floor,cap,edge,quota,matchSize⟩ := Mask.hit.mp hit
  rw [Mask.hit,firstCount]
  omega

theorem lowerCounts (l : L ⊆ H) (hit : Fits N s D F (profile H) s) :
    Same N s D F L H ↔
      s-D ≤ L.card ∧ N-F-D ≤ (verts L).card ∧ N-F-firstCount N F H ≤ rank L := by
  constructor
  · intro same
    obtain ⟨_,_,e,v,_⟩ := Mask.hit.mp ((same _).mpr hit)
    exact ⟨e,v,(Mask.hit.mp ((same _).mpr (firstFits hit))).2.2.2.2⟩
  · rintro ⟨e,v,m⟩ i
    refine ⟨retain l le_rfl,?_⟩
    intro fits
    obtain ⟨floor,cap,_,_,matchSize⟩ := Mask.hit.mp fits
    unfold rank firstCount at m
    exact Mask.hit.mpr ⟨floor,cap,by omega,v,by omega⟩

theorem upperCounts (u : H ⊆ U) (hit : Fits N s D F (profile H) s) :
    Same N s D F H U ↔
      firstCount N F H = (N-F+1)/2 ∨ rank U ≤ N-F-firstCount N F H := by
  obtain ⟨_,_,edge,quota,_⟩ := Mask.hit.mp hit
  obtain ⟨low,cap,_,_,matchSize⟩ := Mask.hit.mp (firstFits hit)
  have size := card_le_card u
  constructor
  · intro same
    by_contra bad
    let i := firstCount N F H - 1
    obtain ⟨_,_,_,more,_⟩ := Mask.hit.mp (retain u le_rfl hit)
    unfold rank at bad
    have extra : Fits N s D F (profile U) i := by
      rw [Mask.hit]
      unfold i
      omega
    obtain ⟨f,_,_,_,m⟩ := Mask.hit.mp ((same i).mpr extra)
    unfold i firstCount at *
    omega
  · intro ok i
    refine ⟨retain u le_rfl,?_⟩
    intro fits
    obtain ⟨f,c,_,_,m⟩ := Mask.hit.mp fits
    unfold rank firstCount at ok
    apply Mask.hit.mpr
    omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
