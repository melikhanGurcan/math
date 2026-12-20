import IntervalCertificates.GroupCountLower
import IntervalCertificates.GroupCountUpper

/- The three cases for a local count contribution. Both endpoint sizes
   can be chosen independently throughout their respective intervals. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H L U Z : Edges} {N s D F i j m : ℕ}

def leastSize (N s D F : ℕ) (E H : Edges) :=
  if Fits N s D F (profile H) s then lowerSize N s D F E H
  else if ∀ q, ¬ Fits N s D F (profile H) q then E.card else H.card

def greatestSize (V : Finset ℕ) (N s D F : ℕ) (H Z : Edges) :=
  if Fits N s D F (profile H) s then upperSize V N F H Z
  else if ∀ q, ¬ Fits N s D F (profile H) q then emptySize N s D F H Z else H.card

structure Window (N s D F : ℕ) (E H Z L U : Edges) : Prop where
  low : E ⊆ L
  left : L ⊆ H
  right : H ⊆ U
  high : U ⊆ Z
  same : Same N s D F L U

theorem belowOfMissed (hit : Fits N s D F (profile H) i)
    (miss : ¬ Fits N s D F (profile H) s) : H.card + D < s := by
  obtain ⟨b,l,_,v,r⟩ := Mask.hit.mp hit
  by_contra no
  exact miss (Mask.hit.mpr ⟨b.trans l,le_rfl,by omega,v,(Nat.sub_le_sub_left l _).trans r⟩)

theorem leastSizeIff (sim : Simple V H) (low : E ⊆ H) :
    (∃ L, E ⊆ L ∧ L ⊆ H ∧ L.card = m ∧ Same N s D F L H) ↔
      leastSize N s D F E H ≤ m ∧ m ≤ H.card := by
  unfold leastSize
  split
  next hit => exact lowerSizeIff sim low hit
  next miss =>
    split
    next empty =>
      constructor
      · rintro ⟨L,e,l,rfl,_⟩
        exact ⟨card_le_card e,card_le_card l⟩
      · rintro ⟨lo,hi⟩
        obtain ⟨L,e,l,c⟩ := exists_subsuperset_card_eq low lo hi
        exact ⟨L,e,l,c,fun q => ⟨retain l le_rfl,fun a => (empty q a).elim⟩⟩
    next nonempty =>
      obtain ⟨q,h⟩ := not_forall.mp nonempty
      have f := not_not.mp h
      constructor
      · rintro ⟨L,_,l,rfl,eq⟩
        have forced := (rigidCounts l (Subset.refl H) f (belowOfMissed f miss) eq).1
        rw [forced]
        exact ⟨le_rfl,le_rfl⟩
      · rintro ⟨lo,hi⟩
        exact ⟨H,low,Subset.refl H,le_antisymm lo hi,fun _ => Iff.rfl⟩

theorem greatestSizeIff (sim : Simple V Z) (high : H ⊆ Z) :
    (∃ U, H ⊆ U ∧ U ⊆ Z ∧ U.card = m ∧ Same N s D F H U) ↔
      H.card ≤ m ∧ m ≤ greatestSize V N s D F H Z := by
  unfold greatestSize
  split
  next hit => exact upperSizeIff sim high hit
  next miss =>
    split
    next empty => exact emptySizeIff high empty
    next nonempty =>
      obtain ⟨q,h⟩ := not_forall.mp nonempty
      have f := not_not.mp h
      constructor
      · rintro ⟨U,r,_,rfl,eq⟩
        have forced := (rigidCounts (Subset.refl H) r f (belowOfMissed f miss) eq).2
        rw [forced]
        exact ⟨le_rfl,le_rfl⟩
      · rintro ⟨lo,hi⟩
        exact ⟨H,Subset.refl H,high,le_antisymm lo hi,fun _ => Iff.rfl⟩

theorem windowSizes (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) :
    (∃ L U, Window N s D F E H Z L U ∧ L.card = i ∧ U.card = j) ↔
      (leastSize N s D F E H ≤ i ∧ i ≤ H.card) ∧
      (H.card ≤ j ∧ j ≤ greatestSize V N s D F H Z) := by
  have simple : Simple V H := fun e h => sim e (high h)
  rw [← leastSizeIff simple low,← greatestSizeIff sim high]
  constructor
  · rintro ⟨L,U,w,l,u⟩
    have h := countsBetween w.left w.right w.same
    exact ⟨⟨L,w.low,w.left,l,h.1⟩,⟨U,w.right,w.high,u,h.2⟩⟩
  · rintro ⟨⟨L,e,l,a,b⟩,⟨U,r,z,c,d⟩⟩
    exact ⟨L,U,⟨e,l,r,z,fun q => (b q).trans (d q)⟩,a,c⟩

theorem around (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z) (N s D F : ℕ) :
    leastSize N s D F E H ≤ H.card ∧ H.card ≤ greatestSize V N s D F H Z := by
  have w : Window N s D F E H Z H H :=
    ⟨low,Subset.refl _,Subset.refl _,high,fun _ => Iff.rfl⟩
  have a := (windowSizes sim low high).mp ⟨H,H,w,rfl,rfl⟩
  exact ⟨a.1.1,a.2.2⟩

/-- All independently chosen intermediate edge sets have the target counts. -/
theorem Window.interior (w : Window N s D F E H Z L U) (G : Edges) (l : L ⊆ G) (u : G ⊆ U) :
    Same N s D F G H :=
  fun i => ((countsBetween l u w.same).1 i).symm.trans
    ((countsBetween w.left w.right w.same).1 i)

end
end IntervalCertificates.Acoustic.Capacity.Berge
