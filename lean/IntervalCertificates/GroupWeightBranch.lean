import IntervalCertificates.GroupWeightPrefix

/- An exact decomposition of the capped lower endpoint by a
   prescribed number of fillers in one cheapest prefix. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H Q R : Edges} {N D s F q r k : ℕ}
variable {w : Finset ℕ → ℤ} {b : ℤ}

def residual (w : Finset ℕ → ℤ) (E : Edges) (e : Finset ℕ) :=
  if e ∈ E then 0 else w e

theorem residualWeight (w : Finset ℕ → ℤ) (E L : Edges) :
    weight w (E ∪ L) = weight w E + weight (residual w E) L := by
  have eq : L.filter (fun e => e ∉ E) = L \ E := by ext; simp
  rw [weightCompletion]
  unfold residual weight
  have step (e : Finset ℕ) : (if e ∈ E then (0:ℤ) else w e) = if e ∉ E then w e else 0 := by
    by_cases h : e ∈ E <;> simp [h]
  simp_rw [step]
  rw [← sum_filter,eq]

theorem reserveSafe (N F D : ℕ) (H : Edges) :
    N-F-D-2*required N F H ≤ 1 ∨ rank H ≤ required N F H := by
  rw [requiredMin]
  omega

def fillers (Q : Edges) (q r k : ℕ) := powersetCard (q - (r+k)) Q

theorem fillerCount (h : Cheapest H Q w q) (r k : ℕ) :
    (fillers Q q r k).card = q.choose (min q (r+k)) := by
  rw [fillers,card_powersetCard,h.2.1]
  by_cases e : r+k ≤ q
  · rw [min_eq_right e,Nat.choose_symm e]
  rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega)]
  simp

def pricedCore (H : Edges) (w : Finset ℕ → ℤ) (r k : ℕ) (b : ℤ) :=
  ∃ C ⊆ H, IncidenceCore r k C ∧ weight w C ≤ b

theorem cappedBranches (sim : Simple V H) (low : E ⊆ H)
    (hit : Fits N s D F (profile H) s)
    (price : ∀ e ∈ H, 0 ≤ residual w E e)
    (quota : q ≤ s-D ∧ s-D ≤ max E.card q)
    (matchSize : r = required N F H) (labels : k = N-F-D-2*r)
    (cheap : Cheapest H Q (residual w E) q) :
    (∃ L, E ⊆ L ∧ L ⊆ H ∧ Same N s D F L H ∧ weight w L ≤ b) ↔
      ∃ R ∈ fillers Q q r k,
        pricedCore (H \ R) (residual w E) r k (b - weight w E - weight (residual w E) R) := by
  subst r k
  constructor
  · rintro ⟨L,l,h,same,bound⟩
    obtain ⟨sz,v,m⟩ := (lowerCounts h hit).mp same
    have sr : Simple V L := fun e a => sim e (h a)
    have safe := reserveSafe N F D H
    have mono := rankMono h
    obtain ⟨C,sub,core⟩ := extractCore sr (r:=required N F H) m v (by omega)
    obtain ⟨R,a,c,d,le⟩ := exchangeFill cheap sub h (quota.1.trans sz) core.size price
    have cut : C ⊆ H \ R := fun _ u =>
      mem_sdiff.mpr ⟨h (sub u),disjoint_left.mp d u⟩
    refine ⟨R,mem_powersetCard.mpr ⟨a,c⟩,C,cut,core,?_⟩
    have eq := residualWeight w E L
    rw [union_eq_right.mpr l] at eq
    unfold weight at *
    rw [sum_union d] at le
    omega
  · rintro ⟨R,Rmem,C,cut,core,bound⟩
    obtain ⟨a,c⟩ := mem_powersetCard.mp Rmem
    have dis : Disjoint C R := disjoint_left.mpr fun _ h => (mem_sdiff.mp (cut h)).2
    have inc : C ∪ R ⊆ H := union_subset (cut.trans sdiff_subset) (a.trans cheap.1)
    let L := E ∪ (C ∪ R)
    have hi : L ⊆ H := union_subset low inc
    have le : E ⊆ L := subset_union_left
    have s1 : C ∪ R ⊆ L := subset_union_right
    have s2 : C ⊆ L := subset_union_left.trans s1
    refine ⟨L,le,hi,(lowerCounts hi hit).mpr ⟨?_,?_,core.matched.trans (rankMono s2)⟩,?_⟩
    · have size := card_le_card s1
      rw [card_union_of_disjoint dis,core.size,c] at size
      have m := card_le_card le
      omega
    · have labels := core.labels.trans (card_le_card (labelsMono s2))
      omega
    · rw [show L = E ∪ (C ∪ R) from rfl,residualWeight]
      unfold weight at *
      rw [sum_union dis]
      omega

end
end IntervalCertificates.Acoustic.Capacity.Berge
