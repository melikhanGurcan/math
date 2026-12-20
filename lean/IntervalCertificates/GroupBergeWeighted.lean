import IntervalCertificates.GroupBergeInterval

/- Nonnegative additive edge weights. The maximum extension can be
   chosen saturated. A minimum-cost matching completion certifies the
   opposite endpoint. The optimizing choices are independent. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H L U Z T : Edges}
variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

def weight (w : Finset ℕ → α) (G : Edges) := ∑ e ∈ G, w e

variable {w : Finset ℕ → α}

theorem weightMono (nw : ∀ e ∈ Z, 0 ≤ w e) (sub : L ⊆ U) (high : U ⊆ Z) :
    weight w L ≤ weight w U :=
  sum_le_sum_of_subset_of_nonneg sub fun e he _ => nw e (high he)

omit [LinearOrder α] [IsOrderedAddMonoid α] in
theorem weightCompletion (w : Finset ℕ → α) (E T : Edges) :
    weight w (E ∪ T) = weight w E + weight w (T \ E) := by
  have eq : (E ∪ T) \ E = T \ E := by
    ext e
    simp only [mem_sdiff,mem_union]
    tauto
  unfold weight
  rw [← sum_sdiff (f:=w) (show E ⊆ E ∪ T from subset_union_left),eq,add_comm]

omit [IsOrderedAddMonoid α] in
theorem minCompletion (w : Finset ℕ → α) (E H : Edges) :
    ∃ T, Top H T ∧ ∀ M, Top H M → weight w (T \ E) ≤ weight w (M \ E) := by
  obtain ⟨M,a⟩ := topExists H
  have ne : (H.powerset.filter (Top H)).Nonempty :=
    ⟨M,mem_filter.mpr ⟨mem_powerset.mpr a.sub,a⟩⟩
  obtain ⟨T,t,minimal⟩ := exists_min_image _ (fun S => weight w (S \ E)) ne
  exact ⟨T,(mem_filter.mp t).2,fun Q h => minimal Q (mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩)⟩

theorem maxSaturated (sim : Simple V Z) (high : H ⊆ Z) (nw : ∀ e ∈ Z, 0 ≤ w e) :
    ∃ R P, R ⊆ V ∧ Valid H R P ∧ (V \ R).card + cost P = rank H ∧
      rank (saturate Z R P) = rank H ∧
      ∀ G, H ⊆ G → G ⊆ Z → rank G ≤ rank H → weight w G ≤ weight w (saturate Z R P) := by
  let family := Z.powerset.filter fun G => H ⊆ G ∧ rank G ≤ rank H
  have ne : family.Nonempty :=
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr high,Subset.refl H,le_rfl⟩⟩
  obtain ⟨U,m,best⟩ := exists_max_image family (weight w) ne
  obtain ⟨a,h,c⟩ := mem_filter.mp m
  have u := mem_powerset.mp a
  obtain ⟨R,r,P,v,le⟩ := barriers sim H U h u
  obtain ⟨ok,sub⟩ := enlarge h u v
  obtain ⟨_,sz,_⟩ := saturation high ok
  have cap : rank (saturate Z R P) ≤ (V \ R).card + cost P := matchingCap sim high ok
  have mono := rankMono (h.trans sub)
  change _ ≤ rank U at le
  refine ⟨R,P,r,ok,by omega,by omega,?_⟩
  intro G low upper small
  exact (best G (mem_filter.mpr ⟨mem_powerset.mpr upper,low,small⟩)).trans (weightMono nw sub sz)

theorem minLowerWeight (nw : ∀ e ∈ Z, 0 ≤ w e)
    (opt : ∀ M, Top H M → weight w (T \ E) ≤ weight w (M \ E)) (s : Stable E H Z L U) :
    weight w (E ∪ T) ≤ weight w L := by
  obtain ⟨M,t⟩ := topExists L
  have a : Top H M := ⟨t.sub.trans s.left,t.size.trans s.start,by rw [t.cov,s.start]⟩
  have b : weight w (E ∪ M) ≤ weight w L :=
    weightMono nw (union_subset s.low t.sub) (s.left.trans (s.right.trans s.high))
  rw [weightCompletion] at b ⊢
  exact (add_le_add le_rfl (opt M a)).trans b

/-- The exact weighted maximum with witnesses for all three extrema. -/
theorem weightedOptimal (sim : Simple V Z) (low : E ⊆ H) (high : H ⊆ Z)
    (nw : ∀ e ∈ Z, 0 ≤ w e) :
    ∃ T U, Top H T ∧ Stable E H Z (E ∪ T) U ∧
      (∀ M, Top H M → weight w (T \ E) ≤ weight w (M \ E)) ∧
      (∀ G, H ⊆ G → G ⊆ Z → rank G ≤ rank H → weight w G ≤ weight w U) ∧
      weight w (U \ (E ∪ T)) = weight w U - weight w E - weight w (T \ E) ∧
      ∀ L G, Stable E H Z L G → weight w (G \ L) ≤ weight w (U \ (E ∪ T)) := by
  obtain ⟨T,t,opt⟩ := minCompletion w E H
  obtain ⟨R,P,_,v,_,r,best⟩ := maxSaturated sim high nw
  obtain ⟨h,u,_⟩ := saturation high v
  have sub := union_subset low t.sub
  have l := upper (H:=E ∪ T) subset_union_right (packed t)
  have a := rankMono sub
  have eq := t.size
  refine ⟨T,_,t,⟨subset_union_left,sub,h,u,by omega,r⟩,opt,best,?_,?_⟩
  · have sum : weight w (saturate Z R P \ (E ∪ T)) =
        weight w (saturate Z R P) - weight w (E ∪ T) := sum_sdiff_eq_sub (sub.trans h)
    rw [sum,weightCompletion,sub_add_eq_sub_sub]
  · intro L G s
    unfold weight
    rw [sum_sdiff_eq_sub (s.left.trans s.right),sum_sdiff_eq_sub (sub.trans h)]
    exact sub_le_sub (best G s.right s.high s.stop.le) (minLowerWeight nw opt s)

end
end IntervalCertificates.Acoustic.Capacity.Berge
