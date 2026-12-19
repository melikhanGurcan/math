import IntervalCertificates.BudgetTimes
import IntervalCertificates.IsolatedGraphs

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {N : ℕ}

omit [DecidableEq I] in
/-- Relabelling both vertices and site indices preserves the size of
    every covered set. Only vertex injectivity is needed here. -/
theorem imageLabels {A : Finset I} {e : I → Finset (Fin N)} {f : ℕ → Finset ℕ}
    {idx : I → ℕ} (keep : ∀ i ∈ A, (e i).image Fin.val = f (idx i)) :
    (A.biUnion e).card = ((A.image idx).biUnion f).card := by
  rw [← card_image_of_injective (A.biUnion e) Fin.val_injective,
      biUnion_image,image_biUnion]
  congr 1
  ext b
  simp only [mem_biUnion]
  constructor <;> rintro ⟨i,h,k⟩ <;> exact ⟨i,h,by simpa only [keep i h] using k⟩

omit [DecidableEq I] in
theorem transferPairs {A T : Finset I} {U : Finset ℕ} {e : I → Finset (Fin N)}
    {f : ℕ → Finset ℕ} {idx : I → ℕ} (keep : ∀ i ∈ A, (e i).image Fin.val = f (idx i))
    (inj : Set.InjOn idx ↑A)
    (mx : MaximalPairs e A T) (my : MaximalPairs f (A.image idx) U) :
    T.card = U.card := by
  have sub (S : Finset I) (h : S ⊆ A) : (S.image idx).card = S.card :=
    card_image_of_injOn (fun _ a _ b => inj (h a) (h b))
  have pack (S : Finset I) (h : S ⊆ A) : Packed e S ↔ Packed f (S.image idx) := by
    unfold Packed
    rw [imageLabels (fun i r => keep i (h r)),sub S h]
  apply le_antisymm
  · have x := my.2.2 _ (image_mono _ mx.1) ((pack _ mx.1).mp mx.2.1)
    rwa [sub _ mx.1] at x
  let P := A.filter (fun i => idx i ∈ U)
  have hp : P ⊆ A := filter_subset _ _
  have eq : P.image idx = U := by
    ext b
    constructor
    · intro h
      obtain ⟨i,a,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp a).2
    intro h
    obtain ⟨i,a,rfl⟩ := mem_image.mp (my.1 h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨a,h⟩,rfl⟩
  have x : Packed e P := (pack _ hp).mpr (by rw [eq]; exact my.2.1)
  rw [← eq,sub P hp]
  exact mx.2.2 P hp x

abbrev Site (g : ℕ) (a : ℕ → Isolated.Group) := Σ j : Fin g, Fin (a j.val).m

namespace Site
variable {g n : ℕ} {a : ℕ → Isolated.Group}

def idx (i : Site g a) : ℕ := i.2.val

theorem endpoints {f : Fin g → ℕ → Finset ℕ}
    (sz : ∀ j : Fin g, ∀ i < (a j.val).m, (f j i).card = 2)
    (sub : ∀ j : Fin g, (range (a j.val).m).biUnion (f j) ⊆ range n)
    (hN : n ≤ N) (i : Site g a) :
    ∃ x y : Fin N, x < y ∧ y.val < n ∧ f i.1 (idx i) = {x.val,y.val} := by
  obtain ⟨x,y,h,u⟩ := card_eq_two.mp (sz i.1 (idx i) i.2.isLt)
  have mem (b : ℕ) (e : b ∈ f i.1 (idx i)) : b < n :=
    mem_range.mp (sub i.1 (mem_biUnion.mpr ⟨_,mem_range.mpr i.2.isLt,e⟩))
  have hx := mem x (by rw [u];simp)
  have hy := mem y (by rw [u];simp)
  rcases lt_or_gt_of_ne h with lt|gt
  · exact ⟨⟨x,by omega⟩,⟨y,by omega⟩,lt,hy,u⟩
  exact ⟨⟨y,by omega⟩,⟨x,by omega⟩,gt,hx,u.trans (by ext b; simp [or_comm])⟩

theorem unique {i k : Site g a} (j : i.1 = k.1) (h : idx i = idx k) : i = k := by
  rcases i with ⟨i,x⟩
  rcases k with ⟨k,y⟩
  change i = k at j
  subst k
  have eq : x = y := Fin.ext h
  rw [eq]

theorem bandImage {z : Room (Site g a) (Fin N) (Fin g)} (ht : ∀ i, z.tag i = i.1)
    (j : Fin g) : (band z j).image idx = range (a j.val).m := by
  ext b
  constructor
  · intro h
    obtain ⟨i,hx,rfl⟩ := mem_image.mp h
    rw [← (mem_filter.mp hx).2,ht]
    exact mem_range.mpr i.2.isLt
  intro h
  let i : Site g a := ⟨j,⟨b,mem_range.mp h⟩⟩
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht i⟩,rfl⟩

theorem bandInj {z : Room (Site g a) (Fin N) (Fin g)} (ht : ∀ i, z.tag i = i.1)
    (j : Fin g) : Set.InjOn (@idx g a) ↑(band z j) := by
  intro i hi k hk h
  exact unique ((ht i).symm.trans (((mem_filter.mp hi).2.trans
    (mem_filter.mp hk).2.symm).trans (ht k))) h

end Site
end
end IntervalCertificates.Acoustic.Budget
