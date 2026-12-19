import IntervalCertificates.Words

/- Positive rows of a normalized cancellation meet every specified cut.
   The proof uses only the two equations on each block. -/

namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ} {u : Weights m}

private def emptyPair (u : Weights m) (i : Fin (m+1)) : Prop :=
  u (A i) = 0 ∧ u (B i) = 0

/-- Vanishing of a pair propagates through a block in either direction. -/
private theorem emptyLink (h : Normal u) (i : Fin m) :
    emptyPair u i.succ ↔ emptyPair u i.castSucc := by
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
    constructor <;> linarith

private theorem emptyFirst (h : Normal u) (i : Fin (m+1)) :
    emptyPair u i ↔ emptyPair u 0 := by
  induction i using Fin.induction with
  | zero => exact Iff.rfl
  | succ i ih => exact (emptyLink h i).trans ih

/-- Normalization rules out a vanishing pair, including for the empty chain. -/
theorem pairPositive (h : Normal u) (i : Fin (m+1)) : 0 < u (A i) + u (B i) := by
  by_contra bad
  have zero : emptyPair u i := by
    constructor <;> linarith [h.1 (A i), h.1 (B i)]
  have all (j : Fin (m+1)) : emptyPair u j :=
    (emptyFirst h j).mpr ((emptyFirst h i).mp zero)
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
theorem normalCovers (h : Normal u) : Covers (rows u) := by
  intro D hd
  by_contra bad
  have zero (r : Row m) (hr : r ∈ D) : u r = 0 := by
    apply le_antisymm _ (h.1 r)
    exact le_of_not_gt fun hp => bad ⟨r, hr, mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  cases hd with
  | vertical i =>
    linarith only [zero (A i) (by simp), zero (B i) (by simp), pairPositive h i]
  | across i =>
    obtain ⟨f,g⟩ := h.2.1 i
    linarith only [f,g, zero (B i.castSucc) (by simp), zero (A i.succ) (by simp),
      pairPositive h i.castSucc, h.1 (E i)]
  | near i =>
    obtain ⟨f,g⟩ := h.2.1 i
    linarith only [f,g, zero (A i.castSucc) (by simp), zero (E i) (by simp),
      pairPositive h i.castSucc, h.1 (A i.succ)]
  | far i =>
    obtain ⟨f,g⟩ := h.2.1 i
    linarith only [f,g, zero (B i.succ) (by simp), zero (E i) (by simp),
      pairPositive h i.castSucc, h.1 (B i.castSucc)]
  | triple i j k hij hjk =>
    have ij : i.succ = j.castSucc := Fin.ext hij
    have jk : j.succ = k.castSucc := Fin.ext hjk
    have gi := (h.2.1 i).2
    obtain ⟨fj,gj⟩ := h.2.1 j
    obtain ⟨fk,gk⟩ := h.2.1 k
    rw [ij] at gi
    rw [jk] at fj gj
    linarith only [gi,fj,gj,fk,gk, zero (E i) (by simp), zero (E j) (by simp),
      zero (E k) (by simp), h.1 (B i.castSucc), h.1 (A k.succ), pairPositive h k.castSucc]

end
end IntervalCertificates.Pentagons
