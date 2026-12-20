import IntervalCertificates.GroupWeightSmall
import IntervalCertificates.GroupCoverClique

/- The scalar Lagrange multiplier for the lower cardinality floor
   can leave a gap. The witnesses have five labels and six edges. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

def gapE : Edges := {{0,1},{0,2}}
def gapA : Edges := insert {3,4} gapE
def gapB : Edges := insert {0,3} gapA
def gapC : Edges := {{0,1},{0,2},{0,3},{0,4},{1,2}}
def gapH : Edges := insert {3,4} gapC

def gapCharge (e : Finset ℕ) : ℤ :=
  if e ∈ gapE then 0 else if e = {3,4} then 6 else if e = {1,2} then 4 else 3

def floorValue (q : ℕ) (b : ℤ) :=
  (∃ L, BaseAdmissible gapE gapH 2 5 L ∧ q ≤ L.card ∧ weight gapCharge L = b) ∧
    ∀ L, BaseAdmissible gapE gapH 2 5 L → q ≤ L.card → b ≤ weight gapCharge L

theorem gapWitnesses :
    BaseAdmissible gapE gapH 2 5 gapA ∧ gapA.card = 3 ∧ weight gapCharge gapA = 6 ∧
    BaseAdmissible gapE gapH 2 5 gapB ∧ gapB.card = 4 ∧ weight gapCharge gapB = 9 ∧
    BaseAdmissible gapE gapH 2 5 gapC ∧ gapC.card = 5 ∧ weight gapCharge gapC = 10 := by
  have a : 2 ≤ rank gapA :=
    (show 2 ≤ ({{0,1},{3,4}} : Edges).card by decide).trans
      (upper (by decide) (by unfold Packed; decide))
  have c : 2 ≤ rank gapC :=
    (show 2 ≤ ({{0,3},{1,2}} : Edges).card by decide).trans
      (upper (by decide) (by unfold Packed; decide))
  refine ⟨⟨by decide,by decide,a,by decide⟩,by decide,by decide,
    ⟨by decide,by decide,a.trans (rankMono (by decide)),by decide⟩,by decide,by decide,
    ⟨by decide,by decide,c,by decide⟩,by decide,by decide⟩

theorem gapShape {L : Edges} (ok : BaseAdmissible gapE gapH 2 5 L) :
    gapA ⊆ L ∨ L = gapC := by
  obtain ⟨e,h,m,t⟩ := ok
  by_cases d : ({3,4} : Finset ℕ) ∈ L
  · exact Or.inl (insert_subset d e)
  have sub : L ⊆ gapC := by
    intro x hx
    exact (mem_insert.mp (h hx)).resolve_left (fun a => d (a ▸ hx))
  have a : ({0,3} : Finset ℕ) ∈ L := by
    by_contra miss
    have l : L ⊆ gapC.erase {0,3} := fun x hx =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ hx),sub hx⟩
    exact (not_lt_of_ge (t.trans (card_le_card (labelsMono l)))) (by decide)
  have b : ({0,4} : Finset ℕ) ∈ L := by
    by_contra miss
    have l : L ⊆ gapC.erase {0,4} := fun x hx =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ hx),sub hx⟩
    exact (not_lt_of_ge (t.trans (card_le_card (labelsMono l)))) (by decide)
  have c : ({1,2} : Finset ℕ) ∈ L := by
    by_contra miss
    obtain ⟨T,u⟩ := topExists L
    have l : T ⊆ gapC.erase {1,2} := fun x hx =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ u.sub hx),sub (u.sub hx)⟩
    have pairs : ∀ f ∈ gapC.erase {1,2}, f.card = 2 ∧ 0 ∈ f := by decide
    have cap := Construction.matchingBound (C:={0}) (T:=∅)
      (fun f hf => (pairs f (l hf)).1)
      (fun f hf => Or.inr ⟨0,(pairs f (l hf)).2,mem_singleton_self _⟩) (packed u)
    rw [card_singleton,card_empty,u.size] at cap
    omega
  refine Or.inr (Subset.antisymm sub ?_)
  exact insert_subset (e (by decide : ({0,1} : Finset ℕ) ∈ gapE)) (insert_subset
    (e (by decide : ({0,2} : Finset ℕ) ∈ gapE)) (insert_subset a (insert_subset b
      (singleton_subset_iff.mpr c))))

theorem gapLower {L : Edges} (ok : BaseAdmissible gapE gapH 2 5 L) :
    (3 ≤ L.card ∧ 6 + 3 * ((L.card : ℤ) - 3) ≤ weight gapCharge L) ∨
    (L.card = 5 ∧ weight gapCharge L = 10) := by
  obtain ⟨_,a,b,_,_,_,_,c,d⟩ := gapWitnesses
  rcases gapShape ok with h | rfl
  · have le := card_le_card h
    refine Or.inl ⟨a.ge.trans le,?_⟩
    have base : ∀ e ∈ gapH \ gapA, 3 ≤ gapCharge e := by decide
    have min : (∑ _e ∈ L \ gapA, (3:ℤ)) ≤ ∑ e ∈ L \ gapA, gapCharge e :=
      sum_le_sum fun e he => base e (mem_sdiff.mpr
        ⟨ok.2.1 (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)
    rw [sum_const,card_sdiff_of_subset h,nsmul_eq_mul] at min
    unfold weight at b ⊢
    rw [← sum_sdiff (f:=gapCharge) h]
    omega
  exact Or.inr ⟨c,d⟩

theorem gapValues : floorValue 3 6 ∧ floorValue 4 9 ∧ floorValue 5 10 := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := gapWitnesses
  refine ⟨⟨⟨gapA,a,b.ge,c⟩,?_⟩,⟨⟨gapB,d,e.ge,f⟩,?_⟩,⟨gapC,g,h.ge,i⟩,?_⟩
  all_goals
    intro L ok lo
    have bounds := gapLower ok
    omega

theorem multiplierGap :
    (∀ L, BaseAdmissible gapE gapH 2 5 L →
      8 ≤ weight gapCharge L + 2 * (4 - (L.card : ℤ))) ∧
    ∀ (d a b : ℤ), 0 < d →
      (∀ L, BaseAdmissible gapE gapH 2 5 L →
        b ≤ d * weight gapCharge L + a * (4 - (L.card : ℤ))) →
      b ≤ 8 * d := by
  constructor
  · intro L h
    have bounds := gapLower h
    omega
  · intro d a b _ bound
    obtain ⟨p,q,r,_,_,_,u,v,w⟩ := gapWitnesses
    have x := bound _ p
    have y := bound _ u
    rw [q,r] at x
    rw [v,w] at y
    norm_num at x y
    omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
