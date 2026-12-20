import IntervalCertificates.GroupBergeCounts

/- Upper endpoints. When s is attained, the floor case is unconstrained
   and the other case uses the shifted matching profile. When no count
   is attained, at most two forbidden counts suffice for every size. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section

variable {V : Finset ℕ} {H U Z : Edges} {N s D F m : ℕ}

def upperSize (V : Finset ℕ) (N F : ℕ) (H Z : Edges) :=
  if firstCount N F H = (N-F+1)/2 then Z.card
  else separatorCap V H Z (N-F-firstCount N F H+1) - 1

def emptySize (N s D F : ℕ) (H Z : Edges) := Fill.ceiling N s D F (fun _ => False) H Z

theorem aboveFloor (h : firstCount N F H ≠ (N-F+1)/2) :
    N-F-firstCount N F H = rank H := by
  unfold firstCount at *
  unfold rank
  omega

theorem upperSizeBound (sim : Simple V Z) (right : H ⊆ U) (high : U ⊆ Z)
    (hit : Fits N s D F (profile H) s) (same : Same N s D F H U) :
    U.card ≤ upperSize V N F H Z := by
  unfold upperSize
  split
  · exact card_le_card high
  next ne =>
    have le := ((upperCounts right hit).mp same).resolve_left ne
    rw [aboveFloor ne] at le ⊢
    have bound := upperBound sim right high (le_antisymm le (rankMono right))
    omega

theorem upperSizeAttained (sim : Simple V Z) (high : H ⊆ Z)
    (hit : Fits N s D F (profile H) s) :
    ∃ U, H ⊆ U ∧ U ⊆ Z ∧ U.card = upperSize V N F H Z ∧ Same N s D F H U := by
  unfold upperSize
  split
  next eq =>
    exact ⟨Z,high,Subset.refl _,rfl,(upperCounts high hit).mpr (Or.inl eq)⟩
  next ne =>
    obtain ⟨U,r,u,eq,c⟩ := upperEndpoint sim high
    rw [aboveFloor ne,← c]
    exact ⟨U,r,u,by omega,(upperCounts r hit).mpr (Or.inr (eq.trans (aboveFloor ne).symm).le)⟩

theorem upperSizeIff (sim : Simple V Z) (high : H ⊆ Z) (hit : Fits N s D F (profile H) s) :
    (∃ U, H ⊆ U ∧ U ⊆ Z ∧ U.card = m ∧ Same N s D F H U) ↔
      H.card ≤ m ∧ m ≤ upperSize V N F H Z := by
  constructor
  · rintro ⟨U,r,z,rfl,eq⟩
    exact ⟨card_le_card r,upperSizeBound sim r z hit eq⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨U,r,z,c,eq⟩ := upperSizeAttained sim high hit
    obtain ⟨B,b,u,a⟩ := exists_subsuperset_card_eq r lo (hi.trans c.ge)
    exact ⟨B,b,u.trans z,a,(countsBetween b u eq).1⟩

theorem emptySizeIff (high : H ⊆ Z) (empty : ∀ i, ¬ Fits N s D F (profile H) i) :
    (∃ U, H ⊆ U ∧ U ⊆ Z ∧ U.card = m ∧ Same N s D F H U) ↔
      H.card ≤ m ∧ m ≤ emptySize N s D F H Z := by
  constructor
  · rintro ⟨U,r,z,rfl,eq⟩
    exact ⟨card_le_card r,ceilingBound r z fun i h => empty i ((eq i).mpr h)⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨U,r,z,c,a⟩ := slot high (K:=fun _ => False) empty lo hi
    exact ⟨U,r,z,c,fun i => ⟨retain r le_rfl,fun h => (a i h).elim⟩⟩

theorem emptyTwo (sim : Simple V Z) (high : H ⊆ Z) (empty : ∀ i, ¬ Fits N s D F (profile H) i) :
    ∃ P : Finset ℕ, P ⊆ Cross.holes N s D F (fun _ => False) Z ∧ P.card ≤ 2 ∧
      ∀ m, H.card ≤ m → m ≤ Z.card →
        (m ≤ emptySize N s D F H Z ↔
         ∀ p ∈ P, m < max (p-D) (max (labelCap V H Z (N-F-D)) (separatorCap V H Z (N-F-p)))) := by
  obtain ⟨P,sub,small,test⟩ := Cross.two N s D F (fun _ => False) high
  refine ⟨P,sub,small,fun m lo hi => ?_⟩
  have check := test m lo hi
  simp only [Cross.limit,exactWidth sim high] at check
  rw [← check]
  constructor
  · exact fun h => slot high empty lo h
  · rintro ⟨U,r,z,rfl,a⟩
    exact ceilingBound r z a

end
end IntervalCertificates.Acoustic.Capacity.Berge
