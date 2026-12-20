import IntervalCertificates.GroupCountEmpty

/- One interval preserving all source counts over ranges of the
   singleton budget D and the reporting cap s. Only the largest cap
   matters. With D increasing, rigidity or saturation handles all
   budgets from the first active one onward. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section

variable {V : Finset ℕ} {H L U : Edges} {N F p q v w d s i : ℕ}

def firstBudget (N F p : ℕ) (H : Edges) := max p (N-F-(verts H).card)

def Across (N F p q v w : ℕ) (L U : Edges) :=
  ∀ D, p ≤ D → D ≤ q → ∀ s, v ≤ s → s ≤ w → Same N s D F L U

theorem raiseBudget (le : p ≤ q) (hit : Fits N s p F (profile H) i) :
    Fits N s q F (profile H) i := by
  obtain ⟨a,b,c,d,e⟩ := Mask.hit.mp hit
  exact Mask.hit.mpr ⟨a,b,(Nat.sub_le_sub_left le _).trans c,
    (Nat.sub_le_sub_left le _).trans d,e⟩

theorem lowerCap (sml : s ≤ w) (eq : Same N w d F L U) : Same N s d F L U := by
  intro k
  have cut (G : Edges) :
      Fits N s d F (profile G) k ↔ Fits N w d F (profile G) k ∧ k ≤ s := by
    rw [Mask.hit,Mask.hit]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans sml,h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  rw [cut L,cut U,eq k]

theorem earlierEmpty (left : L ⊆ H) (right : H ⊆ U) (small : d ≤ q)
    (empty : ∀ i, ¬ Fits N w q F (profile H) i) (eq : Same N w q F L U) :
    Same N w d F L U := by
  intro i
  refine ⟨retain (left.trans right) le_rfl,?_⟩
  intro h
  exact (empty i (retain left le_rfl ((eq i).mpr (raiseBudget small h)))).elim

theorem laterSame (left : L ⊆ H) (right : H ⊆ U) (more : p ≤ d)
    (hit : Fits N w p F (profile H) i) (eq : Same N w p F L U) :
    Same N w d F L U := by
  by_cases below : H.card + p < w
  · obtain ⟨l,r⟩ := rigidCounts left right hit below eq
    rw [l,r]
    exact fun _ => Iff.rfl
  have active := retain right le_rfl hit
  have quota := (Mask.hit.mp active).2.2.2.1
  have size := card_le_card right
  intro k
  refine ⟨retain (left.trans right) le_rfl,?_⟩
  intro f
  obtain ⟨floor,cap,_,_,m⟩ := Mask.hit.mp f
  have first : Fits N w p F (profile U) k :=
    Mask.hit.mpr ⟨floor,cap,by omega,quota,m⟩
  exact raiseBudget more ((eq k).mpr first)

theorem budgetOnset (sim : Simple V H) (pq : p ≤ q)
    (hit : Fits N w q F (profile H) i) :
    p ≤ firstBudget N F p H ∧ firstBudget N F p H ≤ q ∧
      (∃ k, Fits N w (firstBudget N F p H) F (profile H) k) ∧
      ∀ d, p ≤ d → d < firstBudget N F p H → ∀ k, ¬ Fits N w d F (profile H) k := by
  obtain ⟨g,a,b⟩ := (hasCounts sim).mp ⟨i,hit⟩
  unfold firstBudget
  refine ⟨le_max_left _ _,by omega,(hasCounts sim).mpr ⟨g,by omega,b⟩,?_⟩
  intro d small lt k h
  have v := (Mask.hit.mp h).2.2.2.1
  omega

theorem rangeEmpty (left : L ⊆ H) (right : H ⊆ U) (pq : p ≤ q) (vw : v ≤ w)
    (empty : ∀ k, ¬ Fits N w q F (profile H) k) :
    Across N F p q v w L U ↔ Same N w q F L U :=
  ⟨fun all => all q pq le_rfl w vw le_rfl,
   fun eq _ _ hi _ _ cap => lowerCap cap (earlierEmpty left right hi empty eq)⟩

theorem rangeActive (sim : Simple V U) (left : L ⊆ H) (right : H ⊆ U)
    (pq : p ≤ q) (vw : v ≤ w) (hit : Fits N w q F (profile H) i) :
    Across N F p q v w L U ↔
    Same N w (firstBudget N F p H) F L U ∧
      (p < firstBudget N F p H → (verts U).card ≤ (verts H).card) := by
  have simpH : Simple V H := fun e h => sim e (right h)
  obtain ⟨lo,hi,⟨k,active⟩,before⟩ := budgetOnset simpH pq hit
  constructor
  · intro all
    refine ⟨all _ lo hi _ vw le_rfl,?_⟩
    intro crosses
    let d := firstBudget N F p H - 1
    have small : p ≤ d := by unfold d; omega
    have lt : d < firstBudget N F p H := by unfold d; omega
    have prev := all d small (lt.le.trans hi) w vw le_rfl
    by_contra! extra
    have quota : N-F-d ≤ (verts U).card := by
      unfold d
      unfold firstBudget at *
      omega
    obtain ⟨g,_,m⟩ := (hasCounts sim).mp ⟨i,retain right le_rfl hit⟩
    obtain ⟨j,h⟩ := (hasCounts sim).mpr ⟨g,quota,m⟩
    exact before d small lt j (retain left le_rfl ((prev j).mpr h))
  · rintro ⟨eq,bound⟩ d sml _ s _ cap
    apply lowerCap cap
    rcases lt_or_ge d (firstBudget N F p H) with lt | le
    · have labels := bound (lt_of_le_of_lt sml lt)
      intro j
      refine ⟨retain (left.trans right) le_rfl,?_⟩
      intro f
      have quota := (Mask.hit.mp f).2.2.2.1
      unfold firstBudget at lt
      omega
    · exact laterSame left right le active eq

end
end IntervalCertificates.Acoustic.Capacity.Berge
