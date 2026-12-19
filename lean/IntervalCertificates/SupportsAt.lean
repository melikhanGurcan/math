import IntervalCertificates.Perturbation

/- Positive rows of a normalized cancellation meet every specified cut.
   The slope restriction enters through pair propagation and the across cut. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ} {t : Fin m → ℝ} {u : Weights m}

private def emptyPairAt (u : Weights m) (i : Fin (m+1)) : Prop :=
  u (A i) = 0 ∧ u (B i) = 0

/-- Vanishing of a pair propagates through a block in either direction. -/
private theorem emptyLinkAt (ht : ∀ i, 1 < t i) (h : NormalAt t u) (i : Fin m) :
    emptyPairAt u i.succ ↔ emptyPairAt u i.castSucc := by
  obtain ⟨nn, bal, _⟩ := h
  obtain ⟨f, g⟩ := bal i
  have ha := nn (A i.castSucc)
  have hb := nn (B i.castSucc)
  have he := nn (E i)
  have hc := nn (A i.succ)
  have hd := nn (B i.succ)
  constructor
  · rintro ⟨c,d⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    have hz : u (E i) = 0 := by
      refine le_antisymm (le_of_not_gt ?_) he
      intro hp
      have gap := mul_pos (sub_pos.mpr (ht i)) hp
      linarith only [a,b,f,g,hd,gap]
    constructor <;> linarith

private theorem emptyFirstAt (ht : ∀ i, 1 < t i) (h : NormalAt t u) (i : Fin (m+1)) :
    emptyPairAt u i ↔ emptyPairAt u 0 := by
  induction i using Fin.induction with
  | zero => exact Iff.rfl
  | succ i ih => exact (emptyLinkAt ht h i).trans ih

/-- Normalization rules out a vanishing pair, including for the empty chain. -/
theorem pairPositiveAt (ht : ∀ i, 1 < t i) (h : NormalAt t u) (i : Fin (m+1)) : 0 < u (A i) + u (B i) := by
  by_contra bad
  have zero : emptyPairAt u i := by
    constructor <;> linarith [h.1 (A i), h.1 (B i)]
  have all (j : Fin (m+1)) : emptyPairAt u j :=
    (emptyFirstAt ht h j).mpr ((emptyFirstAt ht h i).mp zero)
  have hsum : ∑ r, u r = 0 := by
    apply sum_eq_zero
    rintro (j|j|j) _
    · exact (all j).1
    · exact (all j).2
    · have eq := (h.2.1 j).1
      rw [(all j.castSucc).1,(all j.castSucc).2,(all j.succ).1,(all j.succ).2] at eq
      change u (E j) = 0
      linarith
  linarith [h.2.2]

/-- Every normalized certificate meets every listed pair and triple.
    This direction does not require constructing primal perturbations. -/
theorem normalCoversAt (ht : ∀ i, 1 < t i) (h : NormalAt t u) : Covers (rows u) := by
  intro D hd
  by_contra bad
  have zero (r : Row m) (hr : r ∈ D) : u r = 0 := by
    apply le_antisymm _ (h.1 r)
    exact le_of_not_gt fun hp => bad ⟨r, hr, mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  cases hd with
  | vertical i =>
    linarith only [zero (A i) (by simp), zero (B i) (by simp), pairPositiveAt ht h i]
  | across i =>
    obtain ⟨f,g⟩ := h.2.1 i
    linarith only [f,g, zero (B i.castSucc) (by simp), zero (A i.succ) (by simp),
      pairPositiveAt ht h i.castSucc, h.1 (E i),
      mul_nonneg (le_trans zero_le_one (ht i).le) (h.1 (E i))]
  | near i =>
    obtain ⟨f,g⟩ := h.2.1 i
    rw [zero (E i) (by simp),mul_zero] at g
    linarith only [f,g, zero (A i.castSucc) (by simp), zero (E i) (by simp),
      pairPositiveAt ht h i.castSucc, h.1 (A i.succ)]
  | far i =>
    obtain ⟨f,g⟩ := h.2.1 i
    rw [zero (E i) (by simp),mul_zero] at g
    linarith only [f,g, zero (B i.succ) (by simp), zero (E i) (by simp),
      pairPositiveAt ht h i.castSucc, h.1 (B i.castSucc)]
  | triple i j k hij hjk =>
    have ij : i.succ = j.castSucc := Fin.ext hij
    have jk : j.succ = k.castSucc := Fin.ext hjk
    have gi := (h.2.1 i).2
    obtain ⟨fj,gj⟩ := h.2.1 j
    obtain ⟨fk,gk⟩ := h.2.1 k
    rw [zero (E i) (by simp),mul_zero,ij] at gi
    rw [zero (E j) (by simp),mul_zero] at gj
    rw [zero (E k) (by simp),mul_zero] at gk
    rw [jk] at fj gj
    linarith only [gi,fj,gj,fk,gk, zero (E i) (by simp), zero (E j) (by simp),
      zero (E k) (by simp), h.1 (B i.castSucc), h.1 (A k.succ), pairPositiveAt ht h k.castSucc]

private theorem decreasesAt {u v : Weights m} (h : NormalAt t u) (g : NormalAt t v)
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

private theorem combineAt {u v : Weights m} (h : NormalAt t u) (g : NormalAt t v)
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

/-- Two distinct points on the same support permit the removal of a row. -/
theorem pruneAt {u v : Weights m} (h : NormalAt t u) (g : NormalAt t v)
    (same : rows u = rows v) (hne : u ≠ v) :
    ∃ z : Weights m, NormalAt t z ∧ rows z ⊂ rows u := by
  obtain ⟨i,hi⟩ := decreasesAt h g hne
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
      rw [← same] at mem
      exact ne_of_gt (mem_filter.mp mem).2 hr
    simp [z,hr,vv]
  have sub : rows z ⊆ rows u := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ r,?_⟩
    exact lt_of_le_of_ne (h.1 r) (fun eq => (ne_of_gt (mem_filter.mp hr).2) (hz r eq.symm))
  refine ⟨z,combineAt h g a small bound,(ssubset_iff_of_subset sub).mpr ⟨j,same.symm ▸ hj,?_⟩⟩
  have zero : z j = 0 := by simp [z,a,div_mul_cancel₀ _ vj.ne']
  exact fun hmem => ne_of_gt (mem_filter.mp hmem).2 zero

end
end IntervalCertificates.Pentagons
