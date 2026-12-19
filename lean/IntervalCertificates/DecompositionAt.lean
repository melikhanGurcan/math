import IntervalCertificates.SupportsAt

/- All feasible supports are unions of nonempty families of irreducible
   supports. No restriction on the slopes is needed for this statement. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ} {t : Fin m → ℝ} {u v : Weights m}

theorem normalRowsNonemptyAt (h : NormalAt t u) : (rows u).Nonempty := by
  by_contra bad
  have zero : (∑ i, u i) = 0 := by
    apply sum_eq_zero
    intro i _
    exact le_antisymm (le_of_not_gt fun p =>
      bad ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩) (h.1 i)
  exact one_ne_zero (h.2.2.symm.trans zero)

/-- Averaging realizes the union without introducing any additional row. -/
theorem normalUnionAt (h : NormalAt t u) (g : NormalAt t v) :
    ∃ w, NormalAt t w ∧ rows w = rows u ∪ rows v := by
  refine ⟨fun i => (u i + v i) * (1/2), ⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact mul_nonneg (add_nonneg (h.1 i) (g.1 i)) (by norm_num)
  · intro i
    obtain ⟨h₁,h₂⟩ := h.2.1 i
    obtain ⟨g₁,g₂⟩ := g.2.1 i
    constructor <;> linarith only [h₁,h₂,g₁,g₂]
  · rw [← sum_mul,sum_add_distrib,h.2.2,g.2.2]
    norm_num
  · ext i
    have test (w : Weights m) : i ∈ rows w ↔ 0 < w i :=
      ⟨fun g => (mem_filter.mp g).2, fun g => mem_filter.mpr ⟨mem_univ _,g⟩⟩
    rw [test,mem_union,test,test]
    constructor
    · intro p
      by_cases hu : 0 < u i
      · exact Or.inl hu
      · exact Or.inr (by linarith)
    · rintro (p|p) <;> linarith [h.1 i,g.1 i]

private theorem combineRetainingAt {u v : Weights m} (h : NormalAt t u) (g : NormalAt t v)
    (a : ℝ) (ht : a < 1) (bound : ∀ i, a * v i ≤ u i) :
    NormalAt t (fun i => (u i - a * v i) * (1-a)⁻¹) := by
  refine ⟨fun i => mul_nonneg (sub_nonneg.mpr (bound i))
    (inv_pos.mpr (sub_pos.mpr ht)).le, ?_, ?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := h.2.1 i
    obtain ⟨g₁,g₂⟩ := g.2.1 i
    constructor
    · linarith only [congrArg (fun x => x*(1-a)⁻¹) h₁,
        congrArg (fun x => x*a*(1-a)⁻¹) g₁]
    · linarith only [congrArg (fun x => x*(1-a)⁻¹) h₂,
        congrArg (fun x => x*a*(1-a)⁻¹) g₂]
  · rw [← sum_mul, sum_sub_distrib, ← mul_sum, h.2.2,g.2.2,mul_one,
        mul_inv_cancel₀ (sub_pos.mpr ht).ne']

/-- Remove a row while retaining a prescribed positive coordinate k.
    The direction v vanishes on k. -/
theorem pruneRetainingAt (h : NormalAt t u) (g : NormalAt t v)
    (sub : rows v ⊆ rows u) {k : Row m} (hk : k ∈ rows u) (hn : k ∉ rows v) :
    ∃ z, NormalAt t z ∧ k ∈ rows z ∧ rows z ⊂ rows u := by
  have vk : v k = 0 := le_antisymm (le_of_not_gt fun p =>
    hn (mem_filter.mpr ⟨mem_univ _,p⟩)) (g.1 k)
  have uk : 0 < u k := (mem_filter.mp hk).2
  have inc : ∃ i, u i < v i := by
    by_contra bad
    have ge : ∀ i, v i ≤ u i := fun i => le_of_not_gt (fun p => bad ⟨i,p⟩)
    have lt : (∑ i, v i) < ∑ i, u i :=
      sum_lt_sum (fun i _ => ge i) ⟨k,mem_univ k,vk.trans_lt uk⟩
    exact (ne_of_lt lt) (g.2.2.trans h.2.2.symm)
  obtain ⟨i,hi⟩ := inc
  have vi : 0 < v i := (h.1 i).trans_lt hi
  have ii : i ∈ rows v := mem_filter.mpr ⟨mem_univ i,vi⟩
  obtain ⟨j,hj,least⟩ := exists_min_image (rows v) (fun r => u r / v r) ⟨i,ii⟩
  let a := u j / v j
  have vj : 0 < v j := (mem_filter.mp hj).2
  have small : a < 1 := (least i ii).trans_lt ((div_lt_one vi).mpr hi)
  have bound : ∀ r, a * v r ≤ u r := by
    intro r
    rcases (g.1 r).eq_or_lt with hz|hp
    · simpa [← hz] using h.1 r
    · exact (le_div_iff₀ hp).mp (least r (mem_filter.mpr ⟨mem_univ r,hp⟩))
  let z : Weights m := fun r => (u r - a * v r) * (1-a)⁻¹
  have hz : ∀ r, u r = 0 → z r = 0 := by
    intro r hr
    have vv : v r = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (g.1 r)
      intro hv
      have mem : r ∈ rows v := mem_filter.mpr ⟨mem_univ r,hv⟩
      exact ne_of_gt (mem_filter.mp (sub mem)).2 hr
    simp [z,hr,vv]
  have inside : rows z ⊆ rows u := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ r,?_⟩
    exact lt_of_le_of_ne (h.1 r) (fun eq => (ne_of_gt (mem_filter.mp hr).2) (hz r eq.symm))
  refine ⟨z,combineRetainingAt h g a small bound,?_,
    (ssubset_iff_of_subset inside).mpr ⟨j,sub hj,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [z,vk] using mul_pos uk (inv_pos.mpr (sub_pos.mpr small))
  · have zero : z j = 0 := by simp [z,a,div_mul_cancel₀ _ vj.ne']
    exact fun hmem => ne_of_gt (mem_filter.mp hmem).2 zero

/-- Choose a smallest feasible support inside the original one that still
    contains r. It is minimal even among supports allowed to drop r. -/
theorem irreducibleContainingAt (h : NormalAt t u) {r : Row m} (hr : r ∈ rows u) :
    ∃ v, IrredAt t v ∧ r ∈ rows v ∧ rows v ⊆ rows u := by
  classical
  let F := (rows u).powerset.filter fun S => r ∈ S ∧ ∃ v, NormalAt t v ∧ rows v = S
  have seed : rows u ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hr,u,h,rfl⟩
  obtain ⟨S,hS,least⟩ := exists_min_image F Finset.card ⟨_,seed⟩
  obtain ⟨hs,rs,v,hv,rfl⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  have low (z : Weights m) (hz : NormalAt t z) (rz : r ∈ rows z) (sz : rows z ⊆ rows v) :
      (rows v).card ≤ (rows z).card :=
    least _ (mem_filter.mpr ⟨mem_powerset.mpr (sz.trans sub),rz,z,hz,rfl⟩)
  refine ⟨v,⟨hv,?_⟩,rs,sub⟩
  intro w hw sw
  by_cases rw' : r ∈ rows w
  · rw [eq_of_subset_of_card_le sw (low w hw rw' sw)]
  · obtain ⟨z,hz,rz,sz⟩ := pruneRetainingAt hv hw sw rs rw'
    exact False.elim ((card_lt_card sz).not_ge (low z hz rz sz.1))

/-- The support family can be recovered from its minimal members alone. -/
theorem supportDecompositionAt (t : Fin m → ℝ) (S : Finset (Row m)) :
    (∃ u, NormalAt t u ∧ rows u = S) ↔ S.Nonempty ∧
      ∀ r ∈ S, ∃ v, IrredAt t v ∧ r ∈ rows v ∧ rows v ⊆ S := by
  classical
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨normalRowsNonemptyAt h,fun _ hr => irreducibleContainingAt h hr⟩
  rintro ⟨⟨r,hr⟩,cover⟩
  obtain ⟨v,hv,_,sv⟩ := cover r hr
  let F := S.powerset.filter fun T => ∃ u, NormalAt t u ∧ rows u = T
  have seed : rows v ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sv,v,hv.1,rfl⟩
  obtain ⟨T,hT,largest⟩ := exists_max_image F Finset.card ⟨_,seed⟩
  obtain ⟨ht,u,hu,rfl⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp ht
  refine ⟨u,hu,Subset.antisymm sub ?_⟩
  intro i hi
  obtain ⟨w,hw,iw,sw⟩ := cover i hi
  obtain ⟨z,hz,hunion⟩ := normalUnionAt hu hw.1
  have member : rows u ∪ rows w ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub sw),z,hz,hunion⟩
  have eq := eq_of_subset_of_card_le subset_union_left (largest _ member)
  exact eq.symm ▸ (mem_union.mpr (Or.inr iw) : i ∈ rows u ∪ rows w)

end
end IntervalCertificates.Pentagons
