import IntervalCertificates.Words

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

private def tailRow : Row m → Row (m+1)
  | .inl i => A i.succ
  | .inr (.inl i) => B i.succ
  | .inr (.inr i) => E i.succ

private theorem splitRows {V : Type} [AddCommMonoid V] (f : Row (m+1) → V) :
    ∑ r, f r = f (A 0) + f (B 0) + f (E 0) + ∑ r : Row m, f (tailRow r) := by
  simp only [Fintype.sum_sum_type, tailRow, A,B,E]
  rw [Fin.sum_univ_succ (fun i => f (Sum.inl i)),
      Fin.sum_univ_succ (fun i => f (Sum.inr (Sum.inl i))),
      Fin.sum_univ_succ (fun i => f (Sum.inr (Sum.inr i)))]
  ac_rfl

private theorem asChain (u : Weights m) (hu : ∀ r, 0 ≤ u r) (hb : Balanced u) :
    Chain m (u (A 0)) (u (B 0)) (∑ r, bit (u r)) (∑ r, u r) := by
  induction m with
  | zero =>
    simpa [Fintype.sum_sum_type, A, B] using (Chain.done (hu (A 0)) (hu (B 0)))
  | succ m ih =>
    let v : Weights m := fun r => u (tailRow r)
    have hv : Balanced v := by
      intro i
      simpa only [v,tailRow,A,B,E,Fin.succ_castSucc] using hb i.succ
    have hx := ih v (fun r => hu _) hv
    rw [splitRows (fun r => bit (u r)),splitRows u]
    exact Chain.step (hu _) (hu _) (hu _) (hb 0) hx

theorem normalLower {u : Weights m} (h : Normal u) :
    (5*m+4)/3 ≤ (rows u).card := by
  have ht := asChain u h.1 h.2.1
  rw [h.2.2] at ht
  have hh : ∑ r, bit (u r) = (rows u).card := by
    simp [bit, rows, Finset.sum_boole]
  rw [hh] at ht
  exact supportLower ⟨_,_,ht⟩

private theorem decreases {u v : Weights m} (h : Normal u) (g : Normal v)
    (hne : u ≠ v) : ∃ r, u r < v r := by
  by_contra hf
  have ge : ∀ r, v r ≤ u r := fun r => le_of_not_gt (fun hl => hf ⟨r,hl⟩)
  apply hne
  funext r
  refine le_antisymm (le_of_not_gt ?_) (ge r)
  intro hlt
  have hh : (∑ i, v i) < ∑ i, u i :=
    sum_lt_sum (fun i _ => ge i) ⟨r,mem_univ r,hlt⟩
  exact (ne_of_lt hh) (g.2.2.trans h.2.2.symm)

private theorem combine {u v : Weights m} (h : Normal u) (g : Normal v)
    (t : ℝ) (ht : t < 1) (bound : ∀ i, t * v i ≤ u i) :
    Normal (fun i => (u i - t * v i) * (1-t)⁻¹) := by
  refine ⟨fun i => mul_nonneg (sub_nonneg.mpr (bound i))
    (inv_pos.mpr (sub_pos.mpr ht)).le, ?_, ?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := h.2.1 i
    obtain ⟨g₁,g₂⟩ := g.2.1 i
    constructor
    · linarith only [congrArg (fun x => x*(1-t)⁻¹) h₁,
        congrArg (fun x => x*t*(1-t)⁻¹) g₁]
    · linarith only [congrArg (fun x => x*(1-t)⁻¹) h₂,
        congrArg (fun x => x*t*(1-t)⁻¹) g₂]
  · rw [← sum_mul, sum_sub_distrib, ← mul_sum, h.2.2,g.2.2,mul_one,
        mul_inv_cancel₀ (sub_pos.mpr ht).ne']

/-- Two distinct points on the same support permit the removal of a row. -/
theorem prune {u v : Weights m} (h : Normal u) (g : Normal v)
    (same : rows u = rows v) (hne : u ≠ v) :
    ∃ z : Weights m, Normal z ∧ rows z ⊂ rows u := by
  obtain ⟨i,hi⟩ := decreases h g hne
  have vi : 0 < v i := (h.1 i).trans_lt hi
  have ii : i ∈ rows v := mem_filter.mpr ⟨mem_univ i,vi⟩
  obtain ⟨j,hj,least⟩ := exists_min_image (rows v) (fun r => u r / v r) ⟨i,ii⟩
  let t := u j / v j
  have vj : 0 < v j := (mem_filter.mp hj).2
  have small : t < 1 := (least i ii).trans_lt ((div_lt_one vi).mpr hi)
  have bound : ∀ r, t * v r ≤ u r := by
    intro r
    rcases (g.1 r).eq_or_lt with hz|hp
    · simpa [← hz] using h.1 r
    · exact (le_div_iff₀ hp).mp (least r (mem_filter.mpr ⟨mem_univ r,hp⟩))
  let z : Weights m := fun r => (u r - t * v r) * (1-t)⁻¹
  have hz : ∀ r, u r = 0 → z r = 0 := by
    intro r hr
    have vv : v r = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (g.1 r)
      intro hv
      have mem : r ∈ rows v := mem_filter.mpr ⟨mem_univ r,hv⟩
      rw [← same] at mem
      exact ne_of_gt (mem_filter.mp mem).2 hr
    simp [z,hr,vv]
  have sub : rows z ⊆ rows u := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ r,?_⟩
    exact lt_of_le_of_ne (h.1 r) (fun eq => (ne_of_gt (mem_filter.mp hr).2) (hz r eq.symm))
  refine ⟨z,combine h g t small bound,(ssubset_iff_of_subset sub).mpr ⟨j,same.symm ▸ hj,?_⟩⟩
  have zero : z j = 0 := by simp [z,t,div_mul_cancel₀ _ vj.ne']
  exact fun hmem => ne_of_gt (mem_filter.mp hmem).2 zero

theorem normalUnique {u v : Weights m} (h : Normal u) (g : Normal v)
    (same : rows u = rows v) (short : (rows u).card = (5*m+4)/3) : u = v := by
  by_contra hne
  obtain ⟨z,hz,sub⟩ := prune h g same hne
  exact (not_lt_of_ge ((normalLower hz).trans' short.le)) (card_lt_card sub)

end
end IntervalCertificates.Pentagons
