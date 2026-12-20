import IntervalCertificates.GroupCountWidth

/- For an empty local contribution only the final cap can matter beyond
   label coverage. A single pair of shifted profiles gives the exact
   maximum endpoint. No search over forbidden counts is needed. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section

variable {V : Finset ℕ} {H Z : Edges} {N s D F : ℕ}

theorem hasCounts (sim : Simple V H) :
    (∃ q, Fits N s D F (profile H) q) ↔
      (N-F+1)/2 ≤ s ∧ N-F-D ≤ (verts H).card ∧ N-F-s ≤ rank H := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨l,u,_,v,r⟩ := Mask.hit.mp h
    exact ⟨l.trans u,v,(Nat.sub_le_sub_left u _).trans r⟩
  · rintro ⟨l,v,r⟩
    have one := (netOf sim).big H (Subset.refl H)
    have two : (verts H).card ≤ 2 * H.card := twoSlots id H fun e h => (sim e h).2.le
    refine ⟨min s (H.card+D),Mask.hit.mpr ⟨?_,min_le_left _ _,?_,v,?_⟩⟩
    · omega
    · omega
    · change _ ≤ rank H
      omega

theorem tooSmall (high : H ⊆ Z) (lt : s < (N-F+1)/2) (D : ℕ) :
    emptySize N s D F H Z = Z.card := by
  have empty (G : Edges) : Safe N s D F (fun _ => False) G := by
    intro i h
    obtain ⟨l,r,_⟩ := Mask.hit.mp h
    exact (not_lt_of_ge (l.trans r)) lt
  have hi : Z.card ≤ emptySize N s D F H Z := ceilingBound high (Subset.refl _) (empty Z)
  have lo : H.card ≤ emptySize N s D F H Z := (card_le_card high).trans hi
  obtain ⟨U,_,u,c,_⟩ := slot high (empty H) lo le_rfl
  exact le_antisymm (c.ge.trans (card_le_card u)) hi

theorem emptyProfile (sim : Simple V Z) (high : H ⊆ Z) (ok : (N-F+1)/2 ≤ s)
    (empty : ∀ q, ¬ Fits N s D F (profile H) q) :
    emptySize N s D F H Z + 1 =
      max (labelCap V H Z (N-F-D)) (separatorCap V H Z (N-F-s)) := by
  have missing (U : Edges) (u : U ⊆ Z) :
      Safe N s D F (fun _ => False) U ↔ Cross.Escape N D F s U := by
    have sub : Simple V U := fun e h => sim e (u h)
    change (∀ q, ¬ Fits N s D F (profile U) q) ↔ _
    rw [← not_exists,hasCounts sub]
    change _ ↔ (verts U).card < N-F-D ∨ rank U < N-F-s
    omega
  rw [← exactWidth sim high]
  have lo : H.card ≤ emptySize N s D F H Z :=
    ceilingBound (Subset.refl _) high empty
  obtain ⟨U,r,u,c,a⟩ := slot high empty lo le_rfl
  have lower : emptySize N s D F H Z < Cross.width N D F H Z s :=
    Cross.widthIff.mpr ⟨U,u,r,(missing U u).mp a,c.ge⟩
  apply le_antisymm lower
  by_contra bad
  obtain ⟨G,z,g,w,m⟩ := Cross.widthIff.mp (lt_of_not_ge bad)
  have upper : G.card ≤ emptySize N s D F H Z := ceilingBound g z ((missing G z).mpr w)
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
